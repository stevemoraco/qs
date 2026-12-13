import { promisify } from "node:util";
import { createHash, hkdfSync, scrypt } from "node:crypto";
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

const magic = utf("QSC2");
const stretch = promisify(scrypt);
const fields = [
  32,
  2720,
  ...secretSizes.slice(0, 3),
  serviceSize,
  ...secretSizes,
];
// Length distinguishes even a legacy random IV that happens to start with QSC2.
const legacySize = fields.reduce((sum, n) => sum + n, 12 + 16);

async function wrappingKey(salt) {
  const session = process.env.SESSION_SECRET || "";
  const pepper = process.env.HANDLE_LOOKUP_PEPPER || "";
  const fallback = Buffer.byteLength(session) < 32;
  const database = fallback ? process.env.DATABASE_URL || "" : "";
  check(session || database);
  check(!fallback || database || (pepper && pepper !== session));

  const digest = createHash("sha512");
  function frame(value) {
    const bytes = Buffer.from(value);
    try {
      const length = Buffer.alloc(4);
      length.writeUInt32BE(bytes.length);
      digest.update(length).update(bytes);
    } finally {
      bytes.fill(0);
    }
  }
  frame("grp.chat/QS-AUTH-v2/custody-ikm/v2");
  for (const [name, value] of [
    ["SESSION_SECRET", session],
    ["HANDLE_LOOKUP_PEPPER", pepper],
    ["REPL_ID", process.env.REPL_ID || ""],
    ["DATABASE_URL", database],
  ]) {
    frame(name);
    frame(value);
  }
  const ikm = digest.digest();
  let scryptKey;
  try {
    scryptKey = await stretch(ikm, salt, 64, {
      N: 65536,
      r: 8,
      p: 1,
      maxmem: 128 * 1024 * 1024,
    });
    return new Uint8Array(
      hkdfSync(
        "sha512",
        scryptKey,
        salt,
        "grp.chat/QS-AUTH-v2/custody-kek/v2",
        32,
      ),
    );
  } finally {
    ikm.fill(0);
    scryptKey?.fill(0);
  }
}

// Caller holds the transaction through issuance so concurrent replicas agree
// even when there is no row yet. Never replace unreadable custody material.
export async function bootstrapCustody(tx, pq, now = Date.now()) {
  await tx.query("LOCK TABLE auth_v2_custody IN SHARE ROW EXCLUSIVE MODE");
  const {
    rows: [row],
  } = await tx.query(
    "SELECT salt, sealed FROM auth_v2_custody WHERE singleton",
  );
  const salt = exact(row?.salt ?? random(32), 32);
  const legacy = row?.sealed.length === legacySize;
  let key,
    oldKey,
    raw,
    root,
    service,
    stateKey,
    success = false;
  try {
    if (row && !legacy) {
      exact(row.sealed, legacySize + magic.length);
      equal(row.sealed.subarray(0, magic.length), magic);
    }
    key = await wrappingKey(salt);
    if (row) {
      if (legacy) {
        oldKey = new Uint8Array(
          hkdfSync(
            "sha512",
            process.env.SESSION_SECRET || process.env.DATABASE_URL,
            salt,
            "grp.chat/QS-AUTH-v2/custody/1",
            32,
          ),
        );
        raw = await box(oldKey, "custody/1", row.sealed);
      } else {
        raw = await box(key, "custody/2", row.sealed.subarray(magic.length));
      }
      const [state, pub, ...parts] = split(raw, fields);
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
    if (renew) {
      service?.sk.forEach((k) => k.fill(0));
      service = await issue(pq, root, now);
    }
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
    }
    if (renew || legacy) {
      const sealed = join(magic, await box(key, "custody/2", raw, true));
      await tx.query(
        "INSERT INTO auth_v2_custody(salt,sealed) VALUES($1,$2) ON CONFLICT(singleton) DO UPDATE SET sealed=excluded.sealed",
        [salt, sealed],
      );
    }
    const result = {
      service,
      pin,
      stateKey,
      refreshAt: expires(service) - day,
    };
    success = true;
    return result;
  } finally {
    oldKey?.fill(0);
    key?.fill(0);
    raw?.fill(0);
    root?.sk.forEach((k) => k.fill(0));
    if (!success) {
      stateKey?.fill(0);
      service?.sk.forEach((k) => k.fill(0));
    }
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
