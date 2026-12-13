import { chatRegression } from "./phase1-browser.mjs";
import { serverLookupCode } from "../artifacts/api-server/src/lib/identity-lookup.ts";
import { ml_kem1024 } from "@noble/post-quantum/ml-kem.js";
import { mock } from "node:test";
import { drizzle } from "drizzle-orm/pglite";
import * as schema from "@workspace/db/schema";
import { hashSessionToken } from "../artifacts/api-server/src/lib/session-token.ts";
import { operations } from "../lib/auth-v2/operations.mjs";
import { productionV2 } from "../artifacts/api-server/src/routes/auth-v2-pool.mjs";
import { bootstrapCustody } from "../lib/auth-v2/custody.mjs";
import { random } from "../lib/auth-v2/protocol.mjs";
import { chromium } from "playwright-core";
import { PGlite } from "@electric-sql/pglite";
import { createRequire } from "node:module";
import { execFileSync } from "node:child_process";
import { tmpdir } from "node:os";
import { createHash, createHmac } from "node:crypto";
import { readFileSync, mkdtempSync } from "node:fs";
import { once } from "node:events";
import assert from "node:assert/strict";
import { ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import { authV2 } from "../artifacts/api-server/src/routes/auth-v2.mjs";
import { engine, hash, hex, split, sizes } from "../lib/auth-v2/core.mjs";
import {
  origin,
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
    CREATE TABLE pre_keys(user_id uuid,kem_public_key text,dsa_public_key text,kem_signature text); CREATE TABLE users (id uuid PRIMARY KEY, username text, auth_handle_hash text, password_hash text,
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
  assert(
    !Object.keys(process.env).some((k) =>
      /^QS_V2_|^VITE_QS_SERVICE_SHA512$/.test(k),
    ),
  );
  delete process.env.SESSION_SECRET;
  process.env.DATABASE_URL = "postgres://isolated/" + crypto.randomUUID();
  const pq = await engine(wasm);
  const liveRouter = productionV2(db, requireAuth);
  let service, stateKey, faultRouter;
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
  assert.match(
    read("artifacts/api-server/src/app.ts").toString(),
    /app\.set\("trust proxy", 1\)/,
  );
  app.set("trust proxy", 1);
  app.use(express.json());
  app.use("/api", legacyRoutes);
  app.use("/api/auth/v2", (req, res, next) =>
    (fault ? faultRouter : liveRouter)(req, res, next),
  );
  server = app.listen(0, "127.0.0.1");
  await once(server, "listening");
  const local = "http://127.0.0.1:" + server.address().port;
  const response = await fetch(local + "/api/auth/v2/bootstrap");
  assert.equal(response.status, 200);
  assert.equal(response.headers.get("cache-control"), "no-store");
  const config = await response.json();
  const saved = await db.transaction((tx) => bootstrapCustody(tx, pq));
  ({ service, stateKey } = saved);
  assert.deepEqual(config, {
    rootSha512: hex(saved.pin),
    leafSha512: hex(await hash(service.pub)),
  });
  faultRouter = authV2({
    db,
    wasm,
    stateKey,
    run: operations(instrumented, service),
    service,
    requireAuth,
  });
  console.log(
    "PASS production bootstrap and encrypted reload without v2 environment settings",
  );
  const stage = mkdtempSync(tmpdir() + "/qs-v2-ui-");
  execFileSync(
    "./node_modules/.bin/vite",
    ["build", "--mode", "auth-v2-stage", "--outDir", stage],
    {
      cwd: new URL("../artifacts/web/", import.meta.url),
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
  await page.addInitScript(() => {
    // Simulate providers that acknowledge PRF but defer the outputs to get().
    window.prompts = [];
    let click = 0;
    document.addEventListener("click", () => click++, true);
    for (const method of ["create", "get"]) {
      const native = navigator.credentials[method].bind(navigator.credentials);
      navigator.credentials[method] = async (options) => {
        window.prompts.push([
          method,
          click,
          options.publicKey.allowCredentials?.length ?? 0,
        ]);
        if (
          method === "create" &&
          options.publicKey.pubKeyCredParams.map((p) => p.alg).join() !==
            "-8,-257,-7"
        )
          throw Error();
        const credential = await native(options);
        if (method === "create" && location.pathname === "/register")
          credential.getClientExtensionResults = () => ({
            prf: { enabled: true },
          });
        return credential;
      };
    }
  });
  const me = { username: "sealed", cameraGuardDefault: false },
    bundle = {};
  page.on("pageerror", (e) => console.log(e.name));
  page.on("crash", () => console.log("crash"));
  const cdp = await page.context().newCDPSession(page);
  await cdp.send("WebAuthn.enable");
  const { authenticatorId } = await cdp.send(
    "WebAuthn.addVirtualAuthenticator",
    {
      options: {
        protocol: "ctap2",
        ctap2Version: "ctap2_1",
        transport: "internal",
        hasResidentKey: true,
        hasUserVerification: true,
        isUserVerified: true,
        hasPrf: true,
        automaticPresenceSimulation: true,
      },
    },
  );
  let change,
    last,
    changed,
    finishStatus,
    downloads = 0;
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
    if (
      path === "/checkout" ||
      path === "/register" ||
      path === "/login/legacy" ||
      path === "/login" ||
      path === "/enroll"
    )
      return route.fulfill({ path: stage + "/index.html" });
    if (/^\/(?:assets|guard)\/[a-zA-Z0-9_.-]+$/.test(path))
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
    if (path.startsWith("/api/auth/pq/")) {
      const res = await fetch(local + path, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: req.postDataBuffer(),
      });
      return route.fulfill({
        status: res.status,
        body: await res.text(),
        contentType: "application/json",
      });
    }
    if (!path.startsWith("/api/auth/v2/")) return route.abort();
    if (path.endsWith("/vault")) downloads++;
    if (req.method() === "GET") {
      const res = await fetch(local + path);
      if (path.endsWith("/bootstrap") && change?.[0] === "bootstrap") {
        changed = true;
        return route.fulfill({
          json: { ...config, [change[1]]: "0".repeat(128) },
        });
      }
      return route.fulfill({
        status: res.status,
        body: Buffer.from(await res.arrayBuffer()),
        contentType: res.headers.get("content-type"),
      });
    }

    const body = req.postDataBuffer();
    if (path.endsWith("/finish")) {
      last = body;
      if (change?.[0] === "request") {
        body[change[1]] ^= 1;
        changed = true;
      }
    }
    if (
      path.endsWith("/enroll") &&
      (
        await db.query("SELECT 1 FROM auth_v2_policy WHERE account=$1", [
          account,
        ])
      ).rows.length
    ) {
      assert.equal((await post(path, body, "Bearer " + owner)).status, 401);
      console.log("PASS post-policy v1 enrollment denied");
    }
    const res = await post(path, body, req.headers().authorization);
    if (!res.ok) console.log(path, res.status);
    if (res.ok && path.endsWith("/register")) {
      const {
        rows: [row],
      } = await db.query(
        "SELECT user_id,kem_public_key,dsa_public_key,kem_signature FROM pre_keys",
      );
      Object.assign(bundle, {
        kemPublicKey: row.kem_public_key,
        dsaPublicKey: row.dsa_public_key,
        kemSignature: row.kem_signature,
      });
      Object.assign(me, bundle, { id: row.user_id });
    }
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
  async function run(action, mutation) {
    change = mutation;
    changed = false;
    const start = performance.now();
    finishStatus = undefined;
    if (page.url() !== origin + "/" + action)
      await page.goto(origin + "/" + action);
    await page
      .locator("input[name=handle]")
      .fill(action === "enroll" ? "existing" : "fixture");
    assert.equal(
      await page
        .locator(
          "input[type=password], input[name=phrase], a[href='/login/legacy']",
        )
        .count(),
      0,
    );
    assert.doesNotMatch(
      await page.locator("body").innerText(),
      /device phrase|seed phrase/i,
    );
    await page.locator("form button").click();
    if (action === "register") {
      const unlock = page.getByRole("button", {
        name: "Tap to unlock passkey",
      });
      await unlock.waitFor();
      assert.deepEqual(
        await page.evaluate(() => window.prompts.map((p) => p[0])),
        ["create"],
      );
      await unlock.click();
      const prompts = await page.evaluate(() => window.prompts);
      assert.equal(prompts[1][0], "get");
      assert.equal(prompts[1][2], 1);
      assert(prompts[1][1] > prompts[0][1]);
      console.log("PASS separate create and scoped PRF unlock taps");
    }
    if (action === "enroll") {
      const second = (
        await db.query("SELECT 1 FROM auth_v2_policy WHERE account=$1", [
          account,
        ])
      ).rows.length;
      if (second) {
        await page
          .getByRole("button", { name: "Unlock existing passkey" })
          .click();
        await page
          .getByRole("button", { name: "Create another passkey" })
          .click();
        const prompts = await page.evaluate(() => window.prompts);
        assert.deepEqual(
          prompts.map((p) => p[0]),
          ["get", "create"],
        );
        assert(prompts[1][1] > prompts[0][1]);
      } else
        await page
          .getByRole("button", { name: "Continue with Passkey" })
          .click();
    }
    const ok = await Promise.race([
      page
        .waitForFunction(() => location.pathname === "/app", null, {
          timeout: 90000,
        })
        .then(() => true),
      page
        .locator("form [role=status]")
        .filter({ hasText: /Couldn/ })
        .waitFor({ timeout: 90000 })
        .then(() => false),
    ]);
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
  await chatRegression(page, me, bundle, () => run("register"));
  page.setDefaultTimeout(30000);
  const before = (
    await db.query("SELECT count(*)::int n FROM sessions WHERE auth_version=2")
  ).rows[0].n;
  assert(before >= 1);
  await page.goto(origin);
  assert(
    !(await page.evaluate(async () =>
      (await indexedDB.databases()).some(
        (d) => d.name === "quantumshield-keyring",
      ),
    )),
  );
  await cdp.send("Storage.clearDataForOrigin", {
    origin,
    storageTypes: "indexeddb,local_storage",
  });
  await page.evaluate(() => sessionStorage.clear());
  assert(await run("login"));
  assert.equal(downloads, 1);
  // A valid chain and matching runtime fingerprints cannot override a saved root.
  const swapPin = (replacement) =>
    page.evaluate(
      (value) =>
        new Promise((resolve, reject) => {
          const open = indexedDB.open("qs.auth.v2", 1);
          open.onerror = () => reject(Error());
          open.onsuccess = () => {
            const db = open.result;
            const tx = db.transaction("devices", "readwrite");
            const store = tx.objectStore("devices");
            const old = store.get("service-root");
            store.put(value, "service-root");
            tx.oncomplete = () => {
              db.close();
              resolve(old.result);
            };
            tx.onabort = () => reject(Error());
          };
        }),
      replacement,
    );
  const otherRoot = "1".repeat(128);
  assert.equal(await swapPin(otherRoot), config.rootSha512);
  assert(!(await run("login")));
  assert.equal(await swapPin(config.rootSha512), otherRoot);
  console.log("PASS persistent root mismatch rejected without repinning");
  for (const field of ["rootSha512", "leafSha512"])
    assert(!(await run("login", ["bootstrap", field])));
  assert.equal(
    (
      await db.query(
        "SELECT count(*)::int n FROM sessions WHERE auth_version=2",
      )
    ).rows[0].n,
    before + 1,
  );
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
  await cdp.send("WebAuthn.clearCredentials", { authenticatorId });
  const kem = ml_kem1024.keygen(),
    dsa = ml_dsa87.keygen();
  const b64 = (b) => Buffer.from(b).toString("base64");
  await db.query(
    "UPDATE users SET kem_public_key=$2,dsa_public_key=$3 WHERE id=$1",
    [account, b64(kem.publicKey), b64(dsa.publicKey)],
  );
  await db.query(
    "INSERT INTO identity_codes(owner_user_id,code) VALUES($1,$2)",
    [account, serverLookupCode("existing")],
  );
  await page.goto(origin);
  await page.evaluate(
    ({ slot, salt, keys }) =>
      new Promise((resolve, reject) => {
        sessionStorage.clear();
        localStorage.setItem(slot, salt);
        const req = indexedDB.open("quantumshield-keyring", 1);
        req.onupgradeneeded = () => req.result.createObjectStore("keys");
        req.onsuccess = () => {
          const tx = req.result.transaction("keys", "readwrite");
          for (const [k, v] of Object.entries(keys))
            tx.objectStore("keys").put(v, k);
          tx.oncomplete = () => {
            req.result.close();
            resolve();
          };
          tx.onabort = reject;
        };
      }),
    {
      slot:
        "qs.auth.v1." +
        createHash("sha256")
          .update("quantumshield-identity-v1:existing")
          .digest("hex"),
      salt: b64(salt),
      keys: {
        qs_kem_sk: b64(kem.secretKey),
        qs_kem_pk: b64(kem.publicKey),
        qs_dsa_sk: b64(dsa.secretKey),
        qs_dsa_pk: b64(dsa.publicKey),
      },
    },
  );
  await page.goto(origin + "/login/legacy");
  await page.waitForURL(origin + "/login");
  await page.locator("input[name=handle]").waitFor();
  assert.equal(
    await page.locator("input[type=password], input[name=phrase]").count(),
    0,
  );
  // Only an already authenticated v1 session can migrate its local keys.
  await page.evaluate(
    (token) => sessionStorage.setItem("qs_token", token),
    owner,
  );
  assert(await run("enroll"));
  await db.query(
    "INSERT INTO auth_v2_policy(account,floor,generation) VALUES($1,2,1)",
    [account],
  );
  await page.goto(origin);
  assert(await run("enroll"));
  assert.equal(
    (
      await db.query(
        "SELECT count(*)::int n FROM auth_v2_manifests WHERE account=$1",
        [account],
      )
    ).rows[0].n,
    2,
  );
  assert.equal(
    (
      await db.query(
        "SELECT count(*)::int n FROM auth_v2_policy WHERE account=$1",
        [account],
      )
    ).rows[0].n,
    1,
  );
  console.log(
    "PASS legacy redirect, signed-in upgrade and post-policy generation 2",
  );
  const expired = random(32),
    live = random(32);
  for (const id of [expired, live]) {
    await db.query(
      `INSERT INTO auth_v2_challenges(id,device,transcript,expires_at)
      SELECT $1,device,$2,$3 FROM auth_v2_manifests LIMIT 1`,
      [
        id,
        random(64),
        new Date(Date.now() + (id === expired ? -60000 : 60000)),
      ],
    );
    await db.query("INSERT INTO auth_v2_exchange(id) VALUES ($1)", [id]);
  }
  await db.query("INSERT INTO auth_v2_limits VALUES ($1,0,1)", [expired]);
  await new Promise((resolve) => setTimeout(resolve, 1100));
  const proxy = await fetch(local + "/api/auth/v2/service.bin", {
    headers: { "x-forwarded-for": "192.0.2.1, 192.0.2.2" },
  });
  assert.equal(proxy.status, 200);
  const bucket = createHmac("sha256", stateKey)
    .update("ip")
    .update("192.0.2.2")
    .digest();
  assert.deepEqual(
    (
      await db.query(
        `SELECT
    EXISTS(SELECT FROM auth_v2_limits WHERE bucket=$1) AS forwarded,
    EXISTS(SELECT FROM auth_v2_limits WHERE bucket=$2) AS stale,
    EXISTS(SELECT FROM auth_v2_exchange WHERE id=$2) AS expired,
    EXISTS(SELECT FROM auth_v2_exchange WHERE id=$3) AS live,
    EXISTS(SELECT FROM auth_v2_challenges WHERE id=$2) AS retained`,
        [bucket, expired, live],
      )
    ).rows[0],
    {
      forwarded: true,
      stale: false,
      expired: false,
      live: true,
      retained: true,
    },
  );
  console.log("PASS one-hop IP budget and bounded request-time cleanup");
  console.log(
    "PASS migration replay, component rejection, replay, confirmation and revocation",
  );
} finally {
  await browser?.close();
  server?.close();
  await db.close();
}
