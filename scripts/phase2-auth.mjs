import { mock } from "node:test";
import { drizzle } from "drizzle-orm/pglite";
import * as schema from "@workspace/db/schema";
import { hashSessionToken } from "../artifacts/api-server/src/lib/session-token.ts";
import { consumeRateLimit } from "../artifacts/api-server/src/lib/rate-limit.ts";
import { chromium } from "playwright-core";
import { PGlite } from "@electric-sql/pglite";
import { createRequire } from "node:module";
import { execFileSync } from "node:child_process";
import { tmpdir } from "node:os";
import { createHash } from "node:crypto";
import { readFileSync, mkdtempSync } from "node:fs";
import { once } from "node:events";
import assert from "node:assert/strict";
import { ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import { authV2 } from "../artifacts/api-server/src/routes/auth-v2.mjs";
import { engine, hash, hex, split, sizes } from "../lib/auth-v2/core.mjs";
import {
  origin,
  generate,
  ciphertextSize,
  signatureSize,
} from "../lib/auth-v2/protocol.mjs";
const require = createRequire(
  new URL("../artifacts/api-server/package.json", import.meta.url),
);

const express = require("express");
const read = (file) => readFileSync(new URL("../" + file, import.meta.url));
const wasm = read("lib/auth-v2/core.wasm");
const salt = crypto.getRandomValues(new Uint8Array(32));
const legacy = ml_dsa87.keygen(
  (await import("node:crypto")).pbkdf2Sync(
    "synthetic long phrase for tests",
    salt,
    600000,
    32,
    "sha256",
  ),
);
const account = crypto.randomUUID();
const db = new PGlite();
mock.module("@workspace/db", {
  exports: { ...schema, db: drizzle(db, { schema }) },
});
const { requireAuth } =
  await import("../artifacts/api-server/src/middlewares/auth.ts");
const { default: legacyRoutes } =
  await import("../artifacts/api-server/src/routes/auth.ts");
const owner = crypto.randomUUID();
const app = express();
let browser, server;
try {
  await db.exec(`
    CREATE TABLE users (id uuid PRIMARY KEY, username text, auth_handle_hash text, password_hash text,
      display_name text, avatar_color text, kem_public_key text, dsa_public_key text,
      camera_guard_default boolean DEFAULT false, created_at timestamptz DEFAULT now());
    CREATE TABLE sessions (id uuid PRIMARY KEY DEFAULT gen_random_uuid(), user_id uuid, token text,
      created_at timestamptz DEFAULT now(), expires_at timestamptz);
    CREATE TABLE identity_codes (id uuid PRIMARY KEY DEFAULT gen_random_uuid(), owner_user_id uuid,
      code text UNIQUE, kind text DEFAULT 'alias', visibility_scope text, active boolean DEFAULT true,
      max_uses integer, use_count integer, allowed_codes jsonb, expires_at timestamptz,
      rolled_at timestamptz, created_at timestamptz, updated_at timestamptz);
    CREATE TABLE device_credentials (id uuid PRIMARY KEY DEFAULT gen_random_uuid(), user_id uuid,
      auth_handle_hash text UNIQUE, password_hash text, credential_id text UNIQUE, credential_public_key text,
      credential_counter integer, credential_transports jsonb, label text, linked_by_code text,
      revoked_at timestamptz, created_at timestamptz DEFAULT now());
  `);
  await db.query("INSERT INTO users(id) VALUES ($1)", [account]);
  await db.query(
    "INSERT INTO sessions(user_id,token,expires_at) VALUES($1,$2,now()+interval '1 hour')",
    [account, hashSessionToken(owner)],
  );
  await db.query(
    "INSERT INTO device_credentials(user_id,credential_public_key,credential_id,revoked_at) VALUES ($1,$2,$3,NULL)",
    [
      account,
      Buffer.from(legacy.publicKey).toString("base64"),
      "ml-dsa-87:" +
        createHash("sha256").update(legacy.publicKey).digest("hex"),
    ],
  );
  const sql = read("lib/db/migrations/manual/20261213_auth_v2.sql").toString();
  await db.exec(sql);
  await db.exec(sql);
  assert.throws(() => split(new Uint8Array(7245), [sizes[5][0]]));
  assert.throws(() => split(new Uint8Array(21632), [sizes[4][2]]));
  const pq = await engine(wasm),
    service = generate(pq);
  let fault, faultObserved;
  // Keep ciphertexts, signature bytes and transcript valid. Corrupt only
  // a single server-side shared secret, independently in either direction.
  const instrumented = { ...pq };
  for (const method of ["enc", "dec"]) {
    instrumented[method] = (i, ...args) => {
      const out = pq[method](i, ...args);
      if (fault?.[0] === method && fault[1] === i) {
        const secret = method === "enc" ? out[1] : out;
        secret[0] ^= 1;
        faultObserved = true;
      }
      return out;
    };
  }
  app.use("/api", legacyRoutes);
  app.use(
    "/api/auth/v2",
    authV2({
      db,
      pq: instrumented,
      service,
      limit: (ip) => consumeRateLimit("test-v2:" + ip, 90, 60000, 60000),
      requireAuth,
    }),
  );
  server = app.listen(0, "127.0.0.1");
  await once(server, "listening");
  const local = "http://127.0.0.1:" + server.address().port;
  const stage = mkdtempSync(tmpdir() + "/qs-v2-ui-");
  execFileSync(
    "./node_modules/.bin/vite",
    ["build", "--mode", "auth-v2-stage", "--outDir", stage],
    {
      cwd: new URL("../artifacts/web/", import.meta.url),
      env: {
        ...process.env,
        VITE_QS_SERVICE_SHA512: hex(await hash(service.pub)),
      },
      stdio: "ignore",
    },
  );
  const assets = new Map([
    ["/core.mjs", read("lib/auth-v2/core.mjs")],
    ["/kat.mjs", read("lib/auth-v2/kat.mjs")],
    ["/kat.txt", read("lib/auth-v2/kat.txt")],
    ["/auth-v2/core.wasm", wasm],
    ["/auth-v2/service.bin", Buffer.from(service.pub)],
  ]);
  browser = await chromium.launch({
    executablePath: process.env.CHROME_BIN || "/usr/bin/google-chrome",
  });
  const page = await browser.newPage({ serviceWorkers: "block" });
  let change, last, changed, finishStatus;
  const post = (path, body, authorization) =>
    fetch(local + path, {
      method: "POST",
      body,
      headers: {
        origin,
        ...(authorization ? { authorization } : {}),
        "Content-Type": "application/octet-stream",
      },
    });
  await page.route("**/*", async (route) => {
    const req = route.request(),
      u = new URL(req.url()),
      path = u.pathname;
    if (u.origin !== origin) return route.abort();
    if (path === "/")
      return route.fulfill({
        contentType: "text/html",
        body: "<!doctype html><title>Fixture</title>",
      });
    if (path === "/login" || path === "/enroll")
      return route.fulfill({ path: stage + "/index.html" });
    if (/^\/assets\/[a-zA-Z0-9_.-]+$/.test(path))
      return route.fulfill({ path: stage + path });
    if (path === "/api/auth/me") {
      const me = await fetch(local + path, {
        headers: { authorization: req.headers().authorization },
      });
      return route.fulfill({
        status: me.status,
        body: await me.text(),
        contentType: "application/json",
      });
    }
    if (assets.has(path))
      return route.fulfill({
        contentType: path.endsWith(".mjs")
          ? "text/javascript"
          : "application/octet-stream",
        body: assets.get(path),
      });
    if (!path.startsWith("/api/auth/v2/")) return route.abort();
    const body = req.postDataBuffer();
    if (path.endsWith("/finish")) {
      last = body;
      if (change?.[0] === "request") {
        body[change[1]] ^= 1;
        changed = true;
      }
    }
    const res = await post(path, body, req.headers().authorization);
    if (path.endsWith("/finish")) finishStatus = res.status;
    const data = Buffer.from(await res.arrayBuffer());
    if (res.ok && path.endsWith("/" + change?.[0])) {
      data[change[1]] ^= 1;
      changed = true;
    }
    return route.fulfill({
      status: res.status,
      body: data,
      contentType: "application/octet-stream",
    });
  });
  await page.goto(origin);
  const timings = await page.evaluate(async () => {
    const { test } = await import("/kat.mjs");
    return test(
      await (await fetch("/auth-v2/core.wasm")).arrayBuffer(),
      await (await fetch("/kat.txt")).text(),
    );
  });
  console.log(browser.version(), "KAT", JSON.stringify(timings));
  const handle = createHash("sha256")
    .update("quantumshield-identity-v1:fixture")
    .digest("hex");
  await page.evaluate(
    ({ handle, salt, owner }) => {
      sessionStorage.setItem("qs_token", owner);
      localStorage.setItem("qs.auth.v1." + handle, salt);
    },
    { handle, owner, salt: Buffer.from(salt).toString("base64") },
  );
  async function run(action, mutation) {
    change = mutation;
    changed = false;
    const start = performance.now();
    finishStatus = undefined;
    if (page.url() !== origin + "/" + action)
      await page.goto(origin + "/" + action);
    await page.locator("input[name=handle]").fill("fixture");
    await page
      .locator("input[name=phrase]")
      .fill("synthetic long phrase for tests");
    await page.locator("form button").click();
    const status = page.locator("form [role=status]");
    await status
      .filter({
        hasText: /Device staged|Both sides confirmed|Verification failed/,
      })
      .waitFor({ timeout: 90000 });
    const ok = !(await status.innerText()).includes("failed");
    if (mutation) assert(changed);
    if (mutation?.[0] === "request" || fault) assert.equal(finishStatus, 401);
    console.log(
      action,
      mutation || fault || "unchanged",
      ok,
      Math.round(performance.now() - start),
      "ms",
    );
    return ok;
  }
  assert(await run("enroll"));
  await page.reload();
  assert(await run("login"));
  assert.equal((await post("/api/auth/v2/login/finish", last)).status, 401);
  for (const [side, start] of [
    ["begin", 72],
    ["request", 32],
  ]) {
    for (const offset of [
      0,
      208,
      21904,
      36325,
      ciphertextSize,
      ciphertextSize + 49856,
      ciphertextSize + 99712,
    ]) {
      assert.equal(await run("login", [side, start + offset]), false);
    }
  }
  assert.equal(
    await run("login", ["request", 32 + ciphertextSize + signatureSize]),
    false,
  );
  assert.equal(await run("login", ["finish", 0]), false);
  for (const method of ["enc", "dec"])
    for (let i = 3; i < 7; i++) {
      fault = [method, i];
      faultObserved = false;
      assert.equal(await run("login"), false);
      assert(faultObserved);
      fault = undefined;
    }
  assert(await run("login"));
  await db.exec(
    "INSERT INTO auth_v2_policy SELECT account,2,generation FROM auth_v2_manifests",
  );
  await assert.rejects(db.exec("UPDATE auth_v2_policy SET floor=1"));
  await assert.rejects(
    db.exec(
      "UPDATE auth_v2_challenges SET consumed_at=NULL WHERE consumed_at IS NOT NULL",
    ),
  );
  await db.exec(
    "INSERT INTO auth_v2_revocations(device) SELECT device FROM auth_v2_manifests",
  );
  assert.equal(await run("login"), false);
  assert.equal(
    (
      await db.query(
        "SELECT count(*)::int AS n FROM device_credentials WHERE revoked_at IS NULL",
      )
    ).rows[0].n,
    1,
  );
  console.log(
    "PASS migration replay, component rejection, replay, confirmation and revocation",
  );
} finally {
  await browser?.close();
  server?.close();
  await db.close();
}
