// Staging only. The service keys and the fresh owner middleware must be
// provisioned explicitly. Never mint a v1 bearer session here.
import express from "express";
import { createHash } from "node:crypto";
import { ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import {
  begin,
  finish,
  validateEnrollment,
  manifest,
  confirm,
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
} from "../../../../lib/auth-v2/core.mjs";

export function authV2({ pq, service, db, requireAuth, limit }) {
  const router = express.Router();
  // Single-instance staging only. Losing a process invalidates its challenges.
  const pending = new Map(),
    sessions = new Map();
  function expire() {
    for (const map of [pending, sessions])
      for (const [id, item] of map) {
        if (item.expires <= Date.now()) {
          item.secret?.fill(0);
          item.up?.fill(0);
          item.down?.fill(0);
          map.delete(id);
        }
      }
  }
  const fail = (res) => res.status(401).end();
  router.use((req, res, next) => {
    res.set("Cache-Control", "no-store");
    if (
      req.get("origin") !== origin ||
      !req.is("application/octet-stream") ||
      !limit(req.ip)
    )
      return fail(res);
    expire();
    next();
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
  const enrollmentSize = 36 + 32 + publicSize + 2720 + 2 * signatureSize;
  post(
    "/enroll",
    enrollmentSize + 2592 + 4627,
    async (body, req) => {
      const age = Date.now() - req.sessionCreatedAt.getTime();
      check(age >= 0 && age < 600000);
      const [record, legacy, proof] = split(body, [enrollmentSize, 2592, 4627]);
      equal(record.subarray(0, 36), utf(req.userId));
      check(
        ml_dsa87.verify(proof, record, legacy, {
          context: utf("grp.chat/upgrade/v2"),
        }),
      );
      const { device, pub, certificate } = await validateEnrollment(pq, record);
      const digest = await hash(pub);
      // All inserts share one statement. A conflict rolls back the bundle too.
      const r = await db.query(
        `WITH owner AS (
      SELECT user_id FROM device_credentials
      WHERE user_id=$1 AND credential_public_key=$2 AND credential_id=$7
        AND revoked_at IS NULL AND NOT EXISTS (SELECT FROM auth_v2_policy WHERE account=$1)
      FOR UPDATE
    ), saved AS (
      INSERT INTO auth_v2_bundles(digest,payload) SELECT $3,$4 FROM owner RETURNING digest
    ) INSERT INTO auth_v2_manifests(device,account,generation,bundle,certificate)
      SELECT $5,$1,1,digest,$6 FROM saved RETURNING device`,
        [
          req.userId,
          Buffer.from(legacy).toString("base64"),
          digest,
          pub,
          device,
          certificate,
          "ml-dsa-87:" + createHash("sha256").update(legacy).digest("hex"),
        ],
      );
      check(r.rows.length === 1);
      return digest;
    },
    requireAuth,
  );
  const valid = ` FROM auth_v2_manifests m
    JOIN auth_v2_bundles b ON b.digest=m.bundle
    WHERE m.device=$1 AND NOT EXISTS (SELECT FROM auth_v2_revocations WHERE device=m.device)
    AND NOT EXISTS (SELECT FROM auth_v2_policy WHERE account=m.account AND generation>m.generation)`;
  post("/login/begin", 64, async (hello) => {
    check(pending.size < 128);
    const device = hello.subarray(0, 32);
    const {
      rows: [row],
    } = await db.query(
      "SELECT m.account,m.certificate,b.payload,b.digest" + valid,
      [device],
    );
    equal(await hash(row.payload), row.digest);
    const m = await manifest(
      utf(row.account),
      device,
      row.payload,
      row.certificate.subarray(0, 2720),
    );
    const item = await begin(pq, service, m, row.payload, hello);
    await db.query(
      "INSERT INTO auth_v2_challenges(id,device,transcript,expires_at) VALUES ($1,$2,$3,$4)",
      [item.id, device, item.binding, new Date(item.expires)],
    );
    pending.set(hex(item.id), {
      secret: item.secret,
      expires: item.expires,
      device,
    });
    return item.packet;
  });
  post(
    "/login/finish",
    32 + ciphertextSize + signatureSize + 64,
    async (body) => {
      const id = body.subarray(0, 32),
        key = hex(id),
        item = pending.get(key);
      check(item);
      pending.delete(key);
      try {
        const {
          rows: [row],
        } = await db.query(
          `UPDATE auth_v2_challenges SET consumed_at=clock_timestamp()
        WHERE id=$2 AND device=$1 AND consumed_at IS NULL AND expires_at>clock_timestamp()
        RETURNING transcript`,
          [item.device, id],
        );
        check(row);
        const {
          rows: [account],
        } = await db.query("SELECT b.payload,m.account" + valid, [item.device]);
        const s = await finish(
          pq,
          service,
          account.payload,
          row.transcript,
          item.secret,
          body,
        );
        check(Date.now() < item.expires && sessions.size < 128);
        sessions.set(key, { ...s, device: item.device, expires: item.expires });
        return s.reply;
      } finally {
        item.secret.fill(0);
      }
    },
  );
  post("/session/confirm", 96, async (body) => {
    const [id, proof] = split(body, [32, 64]),
      key = hex(id),
      session = sessions.get(key);
    check(session);
    sessions.delete(key);
    try {
      equal(await confirm(session.up, id), proof);
      const { rows } = await db.query("SELECT m.account" + valid, [
        session.device,
      ]);
      check(rows.length === 1 && session.expires > Date.now());
      return await confirm(session.down, id);
    } finally {
      session.up.fill(0);
      session.down.fill(0);
    }
  });
  router.use((_err, _req, res, _next) => fail(res));
  return router;
}
