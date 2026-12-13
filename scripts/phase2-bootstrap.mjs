// Exercise the same transaction and encrypted storage used by the API.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { PGlite } from "@electric-sql/pglite";
import { engine, equal, hash, hex } from "../lib/auth-v2/core.mjs";
import { bootstrapCustody } from "../lib/auth-v2/custody.mjs";

const read = (path) => readFileSync(new URL("../" + path, import.meta.url));
const db = new PGlite();
const pq = await engine(read("lib/auth-v2/core.wasm"));
const load = (now) => db.transaction((tx) => bootstrapCustody(tx, pq, now));
try {
  process.env.DATABASE_URL = "postgres://fixture/" + crypto.randomUUID();
  process.env.SESSION_SECRET = crypto.randomUUID();
  await db.exec(
    "CREATE TABLE users(id uuid PRIMARY KEY); CREATE TABLE sessions(id uuid PRIMARY KEY);",
  );
  const migration = read(
    "lib/db/migrations/manual/20261213_auth_v2.sql",
  ).toString();
  await db.exec(migration);
  const now = Date.now();
  const [first, second] = await Promise.all([load(now), load(now)]);
  equal(first.service.pub, second.service.pub);
  assert.equal(first.refreshAt, now + 28 * 86400000);
  await db.exec(migration);
  const { rows } = await db.query("SELECT sealed FROM auth_v2_custody");
  assert.equal(rows.length, 1);
  for (const secret of [first.stateKey, ...first.service.sk])
    assert(!Buffer.from(rows[0].sealed).includes(secret));
  const saved = process.env.SESSION_SECRET;
  delete process.env.SESSION_SECRET;
  await assert.rejects(load(now));
  process.env.SESSION_SECRET = saved;
  process.env.DATABASE_URL += "/changed";
  const rotated = await load(first.refreshAt);
  equal(first.pin, rotated.pin);
  equal(first.stateKey, rotated.stateKey);
  assert.notEqual(
    hex(await hash(first.service.pub)),
    hex(await hash(rotated.service.pub)),
  );
  equal(rotated.service.pub, (await load(first.refreshAt)).service.pub);
  await db.query(
    "UPDATE auth_v2_custody SET sealed=set_byte(sealed,0,get_byte(sealed,0)#1)",
  );
  await assert.rejects(load(first.refreshAt));
  console.log(
    "PASS singleton custody, migration replay, KEK rejection, signed rotation, stable root/state and tamper rejection",
  );
} finally {
  pq.destroy();
  await db.close();
}
