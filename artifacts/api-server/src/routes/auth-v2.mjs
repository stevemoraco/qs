import { serverLookupCode } from "../lib/identity-lookup.ts";
import { enrollmentSizes } from "../../../../lib/auth-v2/vault.mjs";
import express from "express";
import { createHmac, randomBytes } from "node:crypto";
import { ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import {
  manifest,
  confirm,
  sessionEnvelope,
  origin,
  publicSize,
  signatureSize,
  ciphertextSize,
} from "../../../../lib/auth-v2/protocol.mjs";
import {
  check,
  equal,
  exact,
  hash,
  hex,
  split,
  utf,
  join,
} from "../../../../lib/auth-v2/core.mjs";
import { box } from "../../../../lib/auth-v2/custody.mjs";
import { hashSessionToken } from "../lib/session-token.ts";

const valid = ` FROM auth_v2_manifests m JOIN auth_v2_bundles b ON b.digest=m.bundle
 WHERE m.device=$1 AND NOT EXISTS (SELECT FROM auth_v2_revocations WHERE device=m.device)
 AND NOT EXISTS (SELECT FROM auth_v2_policy WHERE account=m.account AND generation>m.generation)`;

const uuid = (b) => {
  const s = Buffer.from(b).toString("ascii");
  equal(utf(s), b);
  check(/^[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}$/.test(s));
  return s;
};
export async function transaction(db, fn) {
  if (db.transaction) return db.transaction(fn);
  const client = await db.connect();
  try {
    await client.query("BEGIN");
    const result = await fn(client);
    await client.query("COMMIT");
    return result;
  } catch (e) {
    await client.query("ROLLBACK");
    throw e;
  } finally {
    client.release();
  }
}

export function authV2({ db, run, service, wasm, stateKey, requireAuth }) {
  exact(stateKey, 32);
  const router = express.Router();
  const fingerprints = Promise.all([
    hash(service.certificate.subarray(0, 2720)),
    hash(service.pub),
  ]).then(([root, leaf]) => ({ rootSha512: hex(root), leafSha512: hex(leaf) }));
  const fail = (res) => res.status(401).end();
  async function limit(scope, value, max) {
    const key = createHmac("sha256", stateKey)
      .update(scope)
      .update(value)
      .digest();
    const { rows } = await db.query(
      `INSERT INTO auth_v2_limits AS l (bucket,period,hits)
 VALUES ($1,floor(extract(epoch from clock_timestamp())/60),1)
 ON CONFLICT(bucket) DO UPDATE SET period=excluded.period,
 hits=CASE WHEN l.period=excluded.period THEN l.hits+1 ELSE 1 END
 RETURNING hits`,
      [key],
    );
    check(rows[0].hits <= max);
  }
  // At most one bounded batch per second per instance, only on traffic.
  let nextPrune = 0;
  async function prune() {
    if (Date.now() < nextPrune) return;
    nextPrune = Date.now() + 1000;
    await db.query(`WITH expired AS (
      SELECT x.id FROM auth_v2_exchange x JOIN auth_v2_challenges c USING(id)
      WHERE c.expires_at<=statement_timestamp() LIMIT 128 FOR UPDATE OF x SKIP LOCKED
    ), cleared AS (
      DELETE FROM auth_v2_exchange WHERE id IN (SELECT id FROM expired)
    )
    DELETE FROM auth_v2_limits WHERE bucket IN (
      SELECT bucket FROM auth_v2_limits
      WHERE period < floor(extract(epoch from statement_timestamp())/60)::bigint
      LIMIT 128 FOR UPDATE SKIP LOCKED
    )`);
  }
  router.use(async (req, res, next) => {
    res.set("Cache-Control", "no-store");
    try {
      await limit("ip", req.ip, 180);
      await prune();
      if (req.method === "GET" && req.path === "/bootstrap")
        return res.json(await fingerprints);
      if (req.method === "GET" && req.path === "/core.wasm")
        return res.type("application/wasm").send(Buffer.from(wasm));
      if (req.method === "GET" && req.path === "/service.bin")
        return res
          .type("application/octet-stream")
          .send(Buffer.from(service.certificate));
      check(req.get("origin") === origin && req.is("application/octet-stream"));
      next();
    } catch {
      return fail(res);
    }
  });
  function post(path, size, handler, ...middleware) {
    router.post(
      path,
      ...middleware,
      express.raw({
        type: "application/octet-stream",
        limit: size,
        inflate: false,
      }),
      async (req, res) => {
        try {
          const result = await handler(exact(req.body, size), req);
          res.type("application/octet-stream").send(Buffer.from(result));
        } catch {
          return fail(res);
        }
      },
    );
  }
  async function rootFor(account) {
    const { rows } = await db.query(
      "SELECT substring(certificate from 1 for 2720) AS root FROM auth_v2_manifests WHERE account=$1 AND generation=1",
      [account],
    );
    check(rows.length === 1);
    return rows[0].root;
  }

  function lookup(bytes) {
    const handle = Buffer.from(bytes).toString("utf8");
    check(/^[0-9a-f]{64}$/.test(handle));
    return serverLookupCode(handle);
  }
  post("/vault", 96, async (body) => {
    const [handle, locator] = split(body, [64, 32]);
    const {
      rows: [row],
    } = await db.query(
      `SELECT v.sealed,b.payload FROM auth_v2_encrypted_vaults v
 JOIN auth_v2_manifests m USING(device) JOIN auth_v2_bundles b ON b.digest=m.bundle
 WHERE v.lookup=$1 AND v.locator=$2 AND NOT EXISTS (SELECT FROM auth_v2_revocations WHERE device=v.device)`,
      [lookup(handle), locator],
    );
    check(row);
    return join(row.payload, row.sealed);
  });
  for (const upgrade of [false, true]) {
    post(
      upgrade ? "/enroll" : "/register",
      enrollmentSizes.reduce((a, b) => a + b) + 9254,
      async (body, req) => {
        const [handle, locator, record, kem, dsa, sealed, kemSig, proof] =
          split(body, [...enrollmentSizes, 4627, 4627]);
        const account = uuid(record.subarray(0, 36));
        const code = lookup(handle);
        await limit("enroll", code, 5);
        let generation = 1;
        if (upgrade) {
          const age = Date.now() - req.sessionCreatedAt.getTime();
          check(age >= 0 && age < 600000 && req.userId === account);
          const {
            rows: [current],
          } = await db.query(
            "SELECT max(generation) AS n FROM auth_v2_manifests WHERE account=$1",
            [account],
          );
          if (current.n) {
            generation = Number(current.n) + 1;
            equal(
              await rootFor(account),
              record.subarray(68 + publicSize, 68 + publicSize + 2720),
            );
          }
        }
        check(ml_dsa87.verify(kemSig, kem, dsa));
        check(
          ml_dsa87.verify(proof, await hash(body.subarray(0, -4627)), dsa, {
            context: utf(
              "grp.chat/" + (upgrade ? "enroll" : "register") + "/v2",
            ),
          }),
        );
        const { device, pub, certificate } = await run(
          "validate",
          record,
          generation,
        );
        const digest = await hash(pub);
        const keys = [
          Buffer.from(kem).toString("base64"),
          Buffer.from(dsa).toString("base64"),
        ];
        await transaction(db, async (tx) => {
          if (upgrade) {
            const { rows } = await tx.query(
              `SELECT u.id FROM users u JOIN identity_codes i ON i.owner_user_id=u.id
 WHERE u.id=$1 AND i.code=$2 AND i.active AND i.kind='alias' AND (i.expires_at IS NULL OR i.expires_at>clock_timestamp())
 AND u.kem_public_key=$3 AND u.dsa_public_key=$4
 AND EXISTS(SELECT FROM sessions s WHERE s.user_id=u.id AND s.token=$5 AND s.expires_at>clock_timestamp()
   AND s.created_at>clock_timestamp()-interval '10 minutes' AND s.created_at<=clock_timestamp()
   AND ((s.auth_version=1 AND NOT EXISTS (SELECT FROM auth_v2_policy WHERE account=u.id))
     OR (s.auth_version=2 AND EXISTS (
       SELECT FROM auth_v2_manifests m WHERE m.account=u.id AND m.device=s.auth_v2_device
       AND NOT EXISTS (SELECT FROM auth_v2_revocations WHERE device=m.device)
       AND NOT EXISTS (SELECT FROM auth_v2_policy WHERE account=u.id AND generation>m.generation))))
   FOR UPDATE OF s) FOR UPDATE OF u,i`,
              [
                account,
                code,
                ...keys,
                hashSessionToken(req.headers.authorization.slice(7)),
              ],
            );
            check(rows.length === 1);
          } else {
            await tx.query(
              `INSERT INTO users(id,username,auth_handle_hash,password_hash,kem_public_key,dsa_public_key)
 VALUES($1,$2,$3,'!disabled',$4,$5)`,
              [
                account,
                randomBytes(12).toString("hex"),
                randomBytes(32).toString("hex"),
                ...keys,
              ],
            );
            await tx.query(
              "INSERT INTO pre_keys(user_id,kem_public_key,dsa_public_key,kem_signature) VALUES($1,$2,$3,$4)",
              [account, ...keys, Buffer.from(kemSig).toString("base64")],
            );
            await tx.query(
              "INSERT INTO identity_codes(owner_user_id,code,kind) VALUES($1,$2,'alias')",
              [account, code],
            );
          }
          await tx.query(
            "INSERT INTO auth_v2_bundles(digest,payload) VALUES($1,$2)",
            [digest, pub],
          );
          await tx.query(
            "INSERT INTO auth_v2_manifests(device,account,generation,bundle,certificate) VALUES($1,$2,$5,$3,$4)",
            [device, account, digest, certificate, generation],
          );
          await tx.query(
            "INSERT INTO auth_v2_encrypted_vaults(device,lookup,locator,sealed) VALUES($1,$2,$3,$4)",
            [device, code, locator, sealed],
          );
        });
        return digest;
      },
      ...(upgrade ? [requireAuth] : []),
    );
  }
  post("/generation", 36 + 2720, async (body) => {
    const account = uuid(body.subarray(0, 36));
    equal(await rootFor(account), body.subarray(36));
    const { rows } = await db.query(
      "SELECT max(generation)+1 AS n FROM auth_v2_manifests WHERE account=$1",
      [account],
    );
    const n = Buffer.alloc(8);
    n.writeBigUInt64BE(BigInt(rows[0].n));
    return n;
  });
  post("/revoke", 68 + signatureSize, async (body) => {
    const [id, device, sig] = split(body, [36, 32, signatureSize]);
    const account = uuid(id);
    await limit("revoke", account, 10);
    await run("revoke", await rootFor(account), id, device, sig);
    await transaction(db, async (tx) => {
      const locked = await tx.query(
        "SELECT device FROM auth_v2_manifests WHERE device=$1 AND account=$2 FOR UPDATE",
        [device, account],
      );
      check(locked.rows.length === 1);
      await tx.query(
        "INSERT INTO auth_v2_revocations(device) VALUES ($1) ON CONFLICT DO NOTHING",
        [device],
      );
      await tx.query(
        "UPDATE sessions SET expires_at=clock_timestamp() WHERE auth_version=2 AND auth_v2_device=$1 AND expires_at>clock_timestamp()",
        [device],
      );
    });
    return hash(device);
  });
  post("/login/begin", 64, async (hello) => {
    const device = hello.subarray(0, 32);
    const {
      rows: [row],
    } = await db.query(
      "SELECT m.account,m.generation,m.certificate,b.payload,b.digest" + valid,
      [device],
    );
    check(row);
    await limit("device", device, 32);
    equal(await hash(row.payload), row.digest);
    const m = await manifest(
      utf(row.account),
      device,
      row.payload,
      row.certificate.subarray(0, 2720),
      Number(row.generation),
    );
    const item = await run("begin", m, row.payload, hello);
    try {
      const pending = await box(
        stateKey,
        "begin/" + hex(item.id) + hex(device) + hex(item.binding),
        item.secret,
        true,
      );
      await db.query(
        `WITH c AS (INSERT INTO auth_v2_challenges(id,device,transcript,expires_at)
 VALUES ($1,$2,$3,least($4::timestamptz,clock_timestamp()+interval '60 seconds')) RETURNING id)
 INSERT INTO auth_v2_exchange(id,pending) SELECT id,$5 FROM c`,
        [item.id, device, item.binding, new Date(item.expires), pending],
      );
      return item.packet;
    } finally {
      item.secret.fill(0);
    }
  });
  post(
    "/login/finish",
    32 + ciphertextSize + signatureSize + 64,
    async (body) => {
      const id = body.subarray(0, 32);
      const {
        rows: [row],
      } = await db.query(
        `UPDATE auth_v2_challenges c SET consumed_at=clock_timestamp()
 FROM auth_v2_exchange x WHERE c.id=$1 AND x.id=c.id AND c.consumed_at IS NULL AND c.expires_at>clock_timestamp()
 RETURNING c.device,c.transcript,x.pending`,
        [id],
      );
      check(row);
      const {
        rows: [account],
      } = await db.query("SELECT b.payload,m.account" + valid, [row.device]);
      check(account);
      const binding = hex(id) + hex(row.device) + hex(row.transcript);
      const secret = await box(stateKey, "begin/" + binding, row.pending);
      let s, raw;
      try {
        s = await run("finish", account.payload, row.transcript, secret, body);
        raw = join(s.up, s.down);
        const sealed = await box(stateKey, "confirm/" + binding, raw, true);
        const r = await db.query(
          `UPDATE auth_v2_exchange x SET pending=NULL,confirmation=$2 FROM auth_v2_challenges c
 WHERE x.id=$1 AND c.id=x.id AND c.expires_at>clock_timestamp() RETURNING x.id`,
          [id, sealed],
        );
        check(r.rows.length === 1);
        return s.reply;
      } finally {
        secret.fill(0);
        raw?.fill(0);
        s?.up.fill(0);
        s?.down.fill(0);
      }
    },
  );
  post("/session/confirm", 96, async (body) => {
    const [id, proof] = split(body, [32, 64]);
    const {
      rows: [row],
    } = await db.query(
      `SELECT c.device,c.transcript,x.confirmation FROM auth_v2_challenges c JOIN auth_v2_exchange x USING(id)
 WHERE id=$1 AND consumed_at IS NOT NULL AND expires_at>clock_timestamp() AND confirmation IS NOT NULL`,
      [id],
    );
    check(row);
    const raw = await box(
      stateKey,
      "confirm/" + hex(id) + hex(row.device) + hex(row.transcript),
      row.confirmation,
    );
    try {
      const [up, down] = split(raw, [64, 64]);
      equal(await confirm(up, id), proof);
      const token = randomBytes(48).toString("hex");
      const out = join(
        await confirm(down, id),
        await sessionEnvelope(down, id, utf(token), true),
      );
      await transaction(db, async (tx) => {
        await tx.query(
          "SELECT device FROM auth_v2_manifests WHERE device=$1 FOR UPDATE",
          [row.device],
        );
        const {
          rows: [account],
        } = await tx.query("SELECT m.account" + valid, [row.device]);
        check(account);
        const claimed = await tx.query(
          `UPDATE auth_v2_exchange x SET confirmation=NULL FROM auth_v2_challenges c
 WHERE x.id=$1 AND c.id=x.id AND x.confirmation=$2 AND c.expires_at>clock_timestamp() RETURNING x.id`,
          [id, row.confirmation],
        );
        check(claimed.rows.length === 1);
        await tx.query(
          "INSERT INTO sessions(user_id,token,expires_at,auth_version,auth_v2_device) VALUES($1,$2,clock_timestamp()+interval '1 hour',2,$3)",
          [account.account, hashSessionToken(token), row.device],
        );
      });
      return out;
    } finally {
      raw.fill(0);
    }
  });
  router.use((_err, _req, res, _next) => fail(res));
  return router;
}
