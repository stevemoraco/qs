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
const app = express();
let browser, server;
try {
  await db.exec(
    "CREATE TABLE users(id uuid PRIMARY KEY);CREATE TABLE device_credentials(user_id uuid,credential_public_key text,credential_id text,revoked_at timestamptz)",
  );
  await db.query("INSERT INTO users VALUES ($1)", [account]);
  await db.query("INSERT INTO device_credentials VALUES ($1,$2,$3,NULL)", [
    account,
    Buffer.from(legacy.publicKey).toString("base64"),
    "ml-dsa-87:fixture",
  ]);
  const sql = read("lib/db/migrations/manual/20261213_auth_v2.sql").toString();
  await db.exec(sql);
  await db.exec(sql);
  assert.throws(() => split(new Uint8Array(7245), [sizes[5][0]]));
  assert.throws(() => split(new Uint8Array(21632), [sizes[4][2]]));
  const pq = await engine(wasm),
    service = generate(pq);
  // Exercise the real binary router behind a synthetic owner boundary.
  app.use(
    "/api/auth/v2",
    authV2({
      db,
      pq,
      service,
      limit: () => true,
      requireAuth(req, res, next) {
        req.userId = account;
        req.sessionCreatedAt = new Date();
        next();
      },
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
  let change, last, changed;
  const post = (path, body) =>
    fetch(local + path, {
      method: "POST",
      body,
      headers: { origin, "Content-Type": "application/octet-stream" },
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
    if (path === "/api/auth/me")
      return route.fulfill({ json: { id: account } });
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
    const res = await post(path, body);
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
    ({ handle, salt }) => {
      sessionStorage.setItem("qs_token", crypto.randomUUID());
      localStorage.setItem("qs.auth.v1." + handle, salt);
    },
    { handle, salt: Buffer.from(salt).toString("base64") },
  );
  async function run(action, mutation) {
    change = mutation;
    changed = false;
    const start = performance.now();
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
    console.log(
      action,
      mutation || "valid",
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
