import assert from "node:assert/strict";
import { createHmac } from "node:crypto";
import test from "node:test";

test("public time signatures use only dedicated or instance-local keys", async (t) => {
  t.mock.timers.enable({ apis: ["Date"], now: 1800000000000 });
  t.mock.method(globalThis, "fetch", async () => {
    return new Response(null, { headers: { Date: new Date().toUTCString() } });
  });
  // This standalone test runs in its own Node process.
  process.env.NODE_ENV = "production";
  process.env.SESSION_SECRET = "fixture-session";
  delete process.env.TIME_ATTESTATION_SECRET;
  const load = async (instance) =>
    (await import(`../artifacts/api-server/src/lib/time-quorum.ts?${instance}`))
      .createTimeQuorumAttestation;
  const sign = await load(1);
  const { signature, ...payload } = await sign();
  const mac = (key) =>
    createHmac("sha256", key).update(JSON.stringify(payload)).digest("base64url");
  assert.equal(payload.synthesisMode, "quorum_median");
  assert.notEqual(signature, mac(process.env.SESSION_SECRET));
  assert.deepEqual(await sign(), { ...payload, signature });

  const fresh = await load(2);
  assert.notEqual((await fresh()).signature, signature);
  process.env.TIME_ATTESTATION_SECRET = "";
  const empty = await load(3);
  assert.notEqual((await empty()).signature, mac(""));
  process.env.TIME_ATTESTATION_SECRET = "fixture-time";
  const configured = await load(4);
  assert.deepEqual(await configured(), { ...payload, signature: mac("fixture-time") });
  globalThis.fetch.mock.mockImplementation(async () => new Response(null));
  const fallback = await configured();
  assert.equal(fallback.synthesisMode, "server_fallback");
  assert.equal(fallback.degraded, true);
});
