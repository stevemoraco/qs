// Exercise the same transaction and encrypted storage used by the API.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { PGlite } from "@electric-sql/pglite";
import { engine, equal, hash, hex } from "../lib/auth-v2/core.mjs";
import { createHook } from "node:async_hooks";
import { createHash, hkdfSync, scryptSync } from "node:crypto";
import { productionV2 } from "../artifacts/api-server/src/routes/auth-v2-pool.mjs";
import { bootstrapCustody, box } from "../lib/auth-v2/custody.mjs";

const read = (path) => readFileSync(new URL("../" + path, import.meta.url));
const db = new PGlite();
const pq = await engine(read("lib/auth-v2/core.wasm"));
const load = (now) => db.transaction((tx) => bootstrapCustody(tx, pq, now));
const readRow = async () => {
  const { rows } = await db.query("SELECT salt, sealed FROM auth_v2_custody");
  assert.equal(rows.length, 1);
  return rows[0];
};
function same(a, b) {
  equal(a.pin, b.pin);
  equal(a.stateKey, b.stateKey);
  equal(a.service.pub, b.service.pub);
  assert.equal(a.refreshAt, b.refreshAt);
}

// Independently open the envelope to pin the exact framing and work factor.
async function legacyFixture({ salt, sealed }) {
  assert.equal(Buffer.from(sealed.subarray(0, 4)).toString(), "QSC2");
  const digest = createHash("sha512");
  for (const part of [
    "grp.chat/QS-AUTH-v2/custody-ikm/v2",
    "SESSION_SECRET",
    "weak",
    "HANDLE_LOOKUP_PEPPER",
    process.env.HANDLE_LOOKUP_PEPPER,
    "REPL_ID",
    process.env.REPL_ID,
    "DATABASE_URL",
    process.env.DATABASE_URL,
  ]) {
    const prefix = Buffer.alloc(4);
    prefix.writeUInt32BE(Buffer.byteLength(part));
    digest.update(prefix).update(part);
  }
  const intermediate = scryptSync(digest.digest(), salt, 64, {
    N: 65536,
    r: 8,
    p: 1,
    maxmem: 128 * 1024 * 1024,
  });
  const derive = (input, label) =>
    new Uint8Array(
      hkdfSync("sha512", input, salt, "grp.chat/QS-AUTH-v2/" + label, 32),
    );
  const key = derive(intermediate, "custody-kek/v2");
  const oldKey = derive("weak", "custody/1");
  let raw;
  try {
    raw = await box(key, "custody/2", sealed.subarray(4));
    return await box(oldKey, "custody/1", raw, true);
  } finally {
    raw?.fill(0);
    intermediate.fill(0);
    oldKey.fill(0);
    key.fill(0);
  }
}

async function cachedRequests(first) {
  let calls = 0;
  const hook = createHook({
    init(_, type) {
      if (type === "SCRYPTREQUEST") calls++;
    },
  }).enable();
  let router = productionV2(db, () => assert.fail());
  const request = (url) =>
    new Promise((resolve, reject) => {
      const res = {
        set(name, value) {
          assert.equal(name, "Cache-Control");
          assert.equal(value, "no-store");
          return this;
        },
        status(code) {
          this.code = code;
          return this;
        },
        json: resolve,
        end() {
          resolve(this.code);
        },
      };
      router(
        {
          method: "GET",
          ip: "127.0.0.1",
          path: url.split("?")[0],
          url,
          get: () => "",
        },
        res,
        reject,
      ).catch(reject);
    });
  try {
    const expected = {
      rootSha512: hex(first.pin),
      leafSha512: hex(await hash(first.service.pub)),
    };
    for (const result of await Promise.all([
      request("/bootstrap"),
      request("/bootstrap"),
    ]))
      assert.deepEqual(result, expected);
    assert.equal(calls, 1);
    assert.equal(await request("/login/begin"), 401);
    assert.deepEqual(await request("/bootstrap?ignored=1"), expected);
    assert.equal(calls, 1);
    const saved = process.env.SESSION_SECRET;
    process.env.SESSION_SECRET = "wrong";
    router = productionV2(db, () => assert.fail());
    assert.equal(await request("/bootstrap"), 503);
    assert.equal(await request("/bootstrap"), 503);
    assert.equal(calls, 2);
    process.env.SESSION_SECRET = saved;
  } finally {
    hook.disable();
  }
}
try {
  process.env.REPL_ID = crypto.randomUUID();
  process.env.HANDLE_LOOKUP_PEPPER = crypto.randomUUID();
  process.env.DATABASE_URL = "postgres://fixture/" + crypto.randomUUID();
  process.env.SESSION_SECRET = "weak";
  await db.exec(
    "CREATE TABLE users(id uuid PRIMARY KEY); CREATE TABLE sessions(id uuid PRIMARY KEY);",
  );
  const migration = read(
    "lib/db/migrations/manual/20261213_auth_v2.sql",
  ).toString();
  await db.exec(migration);
  const now = Date.now();
  const [first, second] = await Promise.all([load(now), load(now)]);
  assert.equal(first.refreshAt, now + 28 * 86400000);
  await db.exec(migration);
  same(first, second);
  const row = await readRow();
  for (const secret of [first.stateKey, ...first.service.sk])
    assert(!Buffer.from(row.sealed).includes(secret));
  await cachedRequests(first);
  const legacy = await legacyFixture(row);
  for (const name of [
    "SESSION_SECRET",
    "DATABASE_URL",
    "REPL_ID",
    "HANDLE_LOOKUP_PEPPER",
  ]) {
    const saved = process.env[name];
    process.env[name] += "x";
    await assert.rejects(load(now));
    process.env[name] = saved;
  }
  equal(row.sealed, (await readRow()).sealed);
  // Even a valid custody/1 envelope under the correct session must fail closed.
  const badMagic = Uint8Array.from(row.sealed);
  badMagic[0] ^= 1;
  for (const sealed of [legacy, row.sealed.subarray(4), badMagic]) {
    await db.query("UPDATE auth_v2_custody SET sealed=$1", [sealed]);
    await assert.rejects(load(now));
    const unchanged = await readRow();
    equal(row.salt, unchanged.salt);
    equal(sealed, unchanged.sealed);
  }
  await db.query("UPDATE auth_v2_custody SET sealed=$1", [row.sealed]);
  same(first, await load(now));
  equal(row.sealed, (await readRow()).sealed);
  console.log(
    "PASS weak-secret KDF, single-flight router cache, public fingerprints and strict QSC2 rejection of legacy or malformed rows",
  );

  // A long session secret remains independent of database URL rotation.
  await db.exec("DELETE FROM auth_v2_custody");
  process.env.SESSION_SECRET = crypto.randomUUID();
  const original = await load(now);
  const saved = process.env.SESSION_SECRET;
  delete process.env.SESSION_SECRET;
  await assert.rejects(load(now));
  process.env.SESSION_SECRET = saved;
  process.env.DATABASE_URL += "/changed";
  const rotated = await load(original.refreshAt);
  equal(original.pin, rotated.pin);
  equal(original.stateKey, rotated.stateKey);
  assert.notEqual(
    hex(await hash(original.service.pub)),
    hex(await hash(rotated.service.pub)),
  );
  equal(rotated.service.pub, (await load(original.refreshAt)).service.pub);
  await db.query(
    "UPDATE auth_v2_custody SET sealed=set_byte(sealed,32,get_byte(sealed,32)#1)",
  );
  await assert.rejects(load(original.refreshAt));
  console.log(
    "PASS singleton custody, migration replay, KEK rejection, signed rotation, stable root/state and tamper rejection",
  );
} finally {
  pq.destroy();
  await db.close();
}
