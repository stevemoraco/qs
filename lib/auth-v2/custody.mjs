import { hkdfSync } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import {
  check,
  equal,
  engine,
  exact,
  hash,
  hex,
  join,
  split,
  utf,
} from "./core.mjs";
import {
  random,
  generate,
  secretSizes,
  sign,
  certifiedService,
  publicSize,
  serviceMessage,
  serviceSize,
} from "./protocol.mjs";

export async function box(key, label, data, seal = false) {
  const k = await crypto.subtle.importKey(
    "raw",
    exact(key, 32),
    "AES-GCM",
    false,
    ["encrypt", "decrypt"],
  );
  const iv = seal ? random(12) : data.subarray(0, 12);
  const params = {
    name: "AES-GCM",
    iv,
    additionalData: utf("grp.chat/auth-v2/" + label),
  };
  return seal
    ? join(iv, new Uint8Array(await crypto.subtle.encrypt(params, k, data)))
    : new Uint8Array(await crypto.subtle.decrypt(params, k, data.subarray(12)));
}
export function custodyKey(name) {
  const value = process.env[name];
  check(/^[0-9a-f]{64}$/.test(value));
  return Buffer.from(value, "hex");
}
export async function loadService(path = process.env.QS_V2_SERVICE_FILE) {
  const encoded = process.env.QS_V2_SERVICE_B64;
  check(Boolean(encoded) !== Boolean(path));
  const encrypted = encoded
    ? Buffer.from(encoded, "base64")
    : readFileSync(path);
  if (encoded) check(encrypted.toString("base64") === encoded);
  const bytes = await box(
    custodyKey("QS_V2_SERVICE_KEY"),
    "service",
    encrypted,
  );
  return decodeService(bytes);
}
function decodeService(bytes) {
  const [certificate, ...sk] = split(bytes, [serviceSize, ...secretSizes]);
  return {
    certificate,
    sk,
    pub: certificate.subarray(2720, 2720 + publicSize),
  };
}
const day = 86400000;
async function issue(pq, root, now) {
  const service = generate(pq);
  const until = Buffer.alloc(8);
  until.writeBigUInt64BE(BigInt(now + 29 * day));
  service.certificate = join(
    root.pub,
    service.pub,
    until,
    sign(pq, root.sk, await serviceMessage(service.pub, until)),
  );
  return service;
}

function expires(service) {
  return Number(
    Buffer.from(
      service.certificate.subarray(2720 + publicSize, 2728 + publicSize),
    ).readBigUInt64BE(),
  );
}

// Caller holds the transaction through issuance so concurrent replicas agree
// even when there is no row yet. Never replace unreadable custody material.
export async function bootstrapCustody(tx, pq, now = Date.now()) {
  const secret = process.env.SESSION_SECRET || process.env.DATABASE_URL;
  check(secret);
  await tx.query("LOCK TABLE auth_v2_custody IN SHARE ROW EXCLUSIVE MODE");
  const {
    rows: [row],
  } = await tx.query(
    "SELECT salt, sealed FROM auth_v2_custody WHERE singleton",
  );
  const salt = row?.salt ?? random(32);
  const key = new Uint8Array(
    hkdfSync("sha512", secret, salt, "grp.chat/QS-AUTH-v2/custody/1", 32),
  );
  let raw, root, service, stateKey;
  try {
    if (row) {
      raw = await box(key, "custody/1", row.sealed);
      const [state, pub, ...parts] = split(raw, [
        32,
        2720,
        ...secretSizes.slice(0, 3),
        serviceSize,
        ...secretSizes,
      ]);
      stateKey = state.slice();
      root = { pub, sk: parts.slice(0, 3) };
      service = decodeService(join(...parts.slice(3)));
      equal(pub, service.certificate.subarray(0, 2720));
    } else {
      root = generate(pq, 3);
      stateKey = random(32);
    }
    const pin = await hash(root.pub);
    if (process.env.QS_V2_ROOT_SHA512 !== undefined)
      check(hex(pin) === process.env.QS_V2_ROOT_SHA512);
    const renew = !service || expires(service) <= now + day;
    if (renew) service = await issue(pq, root, now);
    equal(await certifiedService(pq, service.certificate, pin), service.pub);
    if (renew) {
      const next = join(
        stateKey,
        root.pub,
        ...root.sk,
        service.certificate,
        ...service.sk,
      );
      raw?.fill(0);
      raw = next;
      const sealed = await box(key, "custody/1", raw, true);
      await tx.query(
        "INSERT INTO auth_v2_custody(salt,sealed) VALUES($1,$2) ON CONFLICT(singleton) DO UPDATE SET sealed=excluded.sealed",
        [salt, sealed],
      );
    }
    return { service, pin, stateKey, refreshAt: expires(service) - day };
  } finally {
    key.fill(0);
    raw?.fill(0);
    root?.sk.forEach((k) => k.fill(0));
  }
}

export async function configuredCustody(pq) {
  const service = await loadService();
  check(/^[a-f0-9]{128}$/.test(process.env.QS_V2_ROOT_SHA512));
  const pin = Buffer.from(process.env.QS_V2_ROOT_SHA512, "hex");
  equal(await certifiedService(pq, service.certificate, pin), service.pub);
  return {
    service,
    pin,
    stateKey: custodyKey("QS_V2_STATE_KEY"),
    refreshAt: expires(service),
  };
}

// Run offline. Only the encrypted leaf and its independent wrapping key go online.
async function provision([action, rootPath, leafPath]) {
  const pq = await engine(
    readFileSync(new URL("./core.wasm", import.meta.url)),
  );
  const save = (path, bytes) =>
    writeFileSync(path, bytes, { mode: 0o600, flag: "wx" });
  try {
    const key = custodyKey("QS_V2_OFFLINE_KEY");
    if (action === "init") {
      const root = generate(pq, 3);
      save(rootPath, await box(key, "root", join(root.pub, ...root.sk), true));
      save(rootPath + ".pin", hex(await hash(root.pub)));
      return;
    }
    check(action === "issue");
    const [pub, ...sk] = split(await box(key, "root", readFileSync(rootPath)), [
      2720,
      ...secretSizes.slice(0, 3),
    ]);
    const service = await issue(pq, { pub, sk }, Date.now());
    save(
      leafPath,
      await box(
        custodyKey("QS_V2_SERVICE_KEY"),
        "service",
        join(service.certificate, ...service.sk),
        true,
      ),
    );
  } finally {
    pq.destroy();
  }
}
if (
  process.argv[1]?.endsWith("custody.mjs") &&
  import.meta.url === pathToFileURL(process.argv[1]).href
)
  await provision(process.argv.slice(2)).catch(() => {
    console.error("Provisioning failed");
    process.exitCode = 1;
  });
