// Run with pnpm --filter @workspace/scripts run test:enrollment after building web.
// Chromium exercises the actual router and Drizzle queries without a network listener.
import { mock } from "node:test";
import { randomBytes, randomUUID, createHash } from "node:crypto";
import assert from "node:assert/strict";
import path from "node:path";
import { existsSync } from "node:fs";
import { chromium } from "playwright-core";
import { PGlite } from "@electric-sql/pglite";
import { drizzle } from "drizzle-orm/pglite";
import * as schema from "@workspace/db/schema";
import { ml_kem1024 } from "@noble/post-quantum/ml-kem.js";
import { ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import { serverLookupCode } from "../artifacts/api-server/src/lib/identity-lookup.ts";
import { hashSessionToken } from "../artifacts/api-server/src/lib/session-token.ts";
import { createRequire } from "node:module";

const argon2 = createRequire(new URL("../artifacts/api-server/package.json", import.meta.url))("argon2");
const pg = new PGlite();
const db = drizzle(pg, { schema });
mock.module("@workspace/db", { exports: { ...schema, db } });
const { default: router } = await import("../artifacts/api-server/src/routes/auth.ts");
// Exercise the original v1 client directly in Chromium. Its retired forms
// must never be compiled into the shipped signup and login pages.
const { buildSync } = createRequire(new URL("../artifacts/api-server/package.json", import.meta.url))("esbuild");
const legacyClient = buildSync({
  entryPoints: [path.resolve(import.meta.dirname, "../artifacts/web/src/lib/auth.ts")],
  bundle: true, platform: "browser", format: "iife", globalName: "legacyClient", write: false,
}).outputFiles[0].text;
const root = path.resolve(import.meta.dirname, "../artifacts/web/dist/public");
const random = () => randomBytes(32).toString("hex");
const b64 = bytes => Buffer.from(bytes).toString("base64");
const browser = await chromium.launch({ executablePath: process.env.CHROME_BIN || "/usr/bin/google-chrome" });

function api(url, token, body) {
  return new Promise((resolve, reject) => {
    const req = { url, method: body ? "POST" : "GET", body, ip: "fixture",
      headers: token ? { authorization: "Bearer " + token } : {} };
    const res = {
      code: 200,
      status(code) { this.code = code; return this; },
      sendStatus(status) { resolve({status}); },
      json(json) { resolve({status: this.code, json}); },
    };
    router.handle(req, res, () => reject(new Error("Unexpected fixture route failure")));
  });
}

async function exercise(mode) {
  const id = randomUUID(), token = random(), passcode = random(), phrase = random();
  const kem = ml_kem1024.keygen(), dsa = ml_dsa87.keygen();
  const envelope = ml_kem1024.encapsulate(kem.publicKey);
  const alias = "fixture-" + mode;
  const handle = createHash("sha256").update("quantumshield-identity-v1:" + alias).digest("hex");
  const stored = bytes => Buffer.from(bytes).toString(mode === "session" ? "base64url" : "base64");
  const passwordHash = await argon2.hash(passcode);
  await db.insert(schema.usersTable).values({ id, username: alias, authHandleHash: random(),
    passwordHash, kemPublicKey: stored(kem.publicKey), dsaPublicKey: stored(dsa.publicKey) });
  await db.insert(schema.identityCodesTable).values({ code: serverLookupCode(handle), ownerUserId: id });
  await db.insert(schema.deviceCredentialsTable).values({ userId: id, passwordHash, authHandleHash: random(),
    credentialId: mode === "session" ? "old-" + random() : null });
  const before = await db.select().from(schema.usersTable);
  const credentials = await db.select().from(schema.deviceCredentialsTable);
  const session = (value, age) => db.insert(schema.sessionsTable).values({ userId: id, token: hashSessionToken(value),
    createdAt: new Date(Date.now() - age), expiresAt: new Date(Date.now() + 3600000) });
  const stale = random();
  await session(stale, 660000);
  await session(token, 0);
  const challengePath = "/auth/enrollment/challenge";
  assert.equal((await api(challengePath, null, {handle})).status, 401);
  assert.equal((await api(challengePath, stale, {handle})).status, 401);
  const login = ml_dsa87.keygen();
  async function attempt(target = handle, mismatch = false) {
    const { challenge } = (await api(challengePath, token, {handle: target})).json;
    const publicKey = b64(login.publicKey);
    const proof = Buffer.from(JSON.stringify(["grp.chat/enroll/v1", target, challenge,
      publicKey, b64(kem.publicKey), b64(dsa.publicKey)]));
    const data = { handle: target, challenge, publicKey, signature: b64(ml_dsa87.sign(proof, login.secretKey)),
      messageProof: b64(ml_dsa87.sign(proof, mismatch ? login.secretKey : dsa.secretKey)) };
    return (await api("/auth/enrollment", token, data)).status;
  }
  assert.equal(await attempt(random()), 401);
  assert.equal(await attempt(handle, true), 401);
  console.log("ok - " + mode + " requires fresh authorization, owned alias and matching message proof");

  const page = await browser.newPage({serviceWorkers: "block"});
  page.setDefaultTimeout(10000);
  let verified = 0, additions = 0, failures = 0;
  page.on("pageerror", () => failures++);
  await page.route("**/*", async route => {
    const req = route.request();
    const {origin, pathname} = new URL(req.url());
    if (origin !== "https://shield.invalid") return route.abort();
    if (!pathname.startsWith("/api/")) {
      const file = path.join(root, pathname);
      return route.fulfill({path: existsSync(file) ? file : path.join(root, "index.html")});
    }
    const url = pathname.slice(4);
    if (url === "/keys/upload") failures++;
    if (!url.startsWith("/auth/")) return route.fulfill({json: url === "/rooms" ? [] : {}});
    const body = req.postDataJSON();
    const auth = req.headers().authorization?.slice(7);
    if ([phrase, b64(dsa.secretKey), b64(kem.secretKey), alias].some(s => req.postData()?.includes(s))) failures++;
    const result = await api(url, auth, body);
    if (url === "/auth/enrollment" && result.status === 201) {
      additions++;
      if ((await api(url, auth, body)).status !== 401) failures++;
    }
    if (url === "/auth/pq/login" && result.status === 200) {
      if ((await api("/auth/me", result.json.token)).json.id !== id) failures++;
      verified++;
    }
    return route.fulfill(result);
  });
  await page.goto("https://shield.invalid/enroll");
  if (mode === "passcode") {
    await page.addScriptTag({content:legacyClient});
    const missing = await page.evaluate(async ([name,secret,code])=>{
      try { await legacyClient.enrollDevice(name,secret,code); return false; }
      catch(e){return e.message.includes("original browser");}
    },[alias,phrase,passcode]);
    assert(missing);
    assert.equal(additions, 0);
    assert.ok(await page.evaluate(() => !Object.keys(localStorage).some(k => k.startsWith("qs.auth.v1."))));
    console.log("ok - missing keyring stops enrollment without saving a login");
  }
  const keys = {qs_kem_pk:b64(kem.publicKey), qs_kem_sk:b64(kem.secretKey),
    qs_dsa_pk:b64(dsa.publicKey), qs_dsa_sk:b64(dsa.secretKey), qs_historical_keyring_v1:"[]"};
  await page.evaluate(async ({keys, initial}) => {
    if (initial) sessionStorage.setItem("qs_token", initial);
    await new Promise((resolve, reject) => {
      const open = indexedDB.open("quantumshield-keyring", 1);
      open.onupgradeneeded = () => open.result.createObjectStore("keys");
      open.onsuccess = () => {
        const tx = open.result.transaction("keys","readwrite");
        for (const [key,value] of Object.entries(keys)) tx.objectStore("keys").put(value,key);
        tx.oncomplete = () => { open.result.close(); resolve(); };
        tx.onabort = reject;
      };
    });
  }, {keys, initial: mode === "session" ? token : null});
  await page.reload();
  await page.addScriptTag({content:legacyClient});
  await page.evaluate(async ([name,secret,code])=>{
    const auth=await legacyClient.enrollDevice(name,secret,code??undefined);
    legacyClient.setToken(auth.token);
  },[alias,phrase,mode==="passcode"?passcode:null]);
  await page.goto("https://shield.invalid/app");
  await page.getByTestId("button-logout").waitFor();
  assert.equal(additions, 1);
  assert.equal(verified, 1);
  assert.equal(await attempt(), 401);
  assert.ok(JSON.stringify(before) === JSON.stringify(await db.select().from(schema.usersTable)));
  const after = await db.select().from(schema.deviceCredentialsTable);
  assert.equal(after.length, credentials.length + 1);
  assert.ok(credentials.every(c => after.some(d => JSON.stringify(c) === JSON.stringify(d))));
  console.log("ok - " + mode + " adds one credential, rejects replay and re-enrollment, and signs into the original account");

  await page.evaluate(() => sessionStorage.clear());
  await page.goto("https://shield.invalid/login");
  await page.addScriptTag({content:legacyClient});
  await page.evaluate(async ([name,secret])=>{
    const auth=await legacyClient.authenticateDevice(name,secret);
    legacyClient.setToken(auth.token);
  },[alias,phrase]);
  await page.goto("https://shield.invalid/app");
  await page.getByTestId("button-logout").waitFor();
  assert.equal(verified, 2);
  const saved = await page.evaluate(async () => new Promise(resolve => {
    const open = indexedDB.open("quantumshield-keyring", 1);
    open.onsuccess = () => {
      const tx = open.result.transaction("keys","readonly");
      const store = tx.objectStore("keys"), ids = store.getAllKeys(), values = store.getAll();
      tx.oncomplete = () => resolve(Object.fromEntries(ids.result.map((key,i) => [key, values.result[i]])));
    };
  }));
  assert.ok(Object.entries(keys).every(([k,v]) => saved[k] === v));
  assert.ok(Buffer.from(ml_kem1024.decapsulate(envelope.cipherText, Buffer.from(saved.qs_kem_sk,"base64"))).equals(envelope.sharedSecret));
  assert.equal(failures, 0);
  console.log("ok - " + mode + " fresh login preserves IndexedDB and opens a pre-enrollment envelope");
  await page.close();
}

try {
  await pg.exec(`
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
  await exercise("session");
  await exercise("passcode");
} finally { await browser.close(); await pg.close(); }
