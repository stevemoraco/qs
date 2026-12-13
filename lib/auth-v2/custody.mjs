import { readFileSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { check, engine, exact, hash, hex, join, split, utf } from "./core.mjs";
import {
  random,
  generate,
  secretSizes,
  sign,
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
  const [certificate, ...sk] = split(bytes, [serviceSize, ...secretSizes]);
  return { certificate, sk, pub: certificate.subarray(2720, 2720 + 1390869) };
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
    const service = generate(pq);
    const until = Buffer.alloc(8);
    until.writeBigUInt64BE(BigInt(Date.now() + 30 * 86400000));
    const cert = join(
      pub,
      service.pub,
      until,
      sign(pq, sk, await serviceMessage(service.pub, until)),
    );
    save(
      leafPath,
      await box(
        custodyKey("QS_V2_SERVICE_KEY"),
        "service",
        join(cert, ...service.sk),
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
