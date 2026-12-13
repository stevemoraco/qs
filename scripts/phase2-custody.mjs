// Verify offline issuance, reload and leaf rotation with disposable keys.
import { execFileSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { fileURLToPath } from "node:url";
import { engine, equal, check } from "../lib/auth-v2/core.mjs";
import { certifiedService } from "../lib/auth-v2/protocol.mjs";
import { loadService } from "../lib/auth-v2/custody.mjs";
const path = mkdtempSync(tmpdir() + "/qs-custody-");
const command = fileURLToPath(
  new URL("../lib/auth-v2/custody.mjs", import.meta.url),
);
const env = {
  QS_V2_OFFLINE_KEY: randomBytes(32).toString("hex"),
  QS_V2_SERVICE_KEY: randomBytes(32).toString("hex"),
};
const provision = (...args) =>
  execFileSync(process.execPath, [command, ...args], { env, stdio: "ignore" });
const root = path + "/root";
provision("init", root);
const pin = Buffer.from(readFileSync(root + ".pin", "utf8"), "hex");
const pq = await engine(
  readFileSync(new URL("../lib/auth-v2/core.wasm", import.meta.url)),
);
process.env.QS_V2_SERVICE_KEY = env.QS_V2_SERVICE_KEY;
try {
  let last;
  for (const leaf of [path + "/first", path + "/next"]) {
    provision("issue", root, leaf);
    delete process.env.QS_V2_SERVICE_B64;
    process.env.QS_V2_SERVICE_FILE = leaf;
    const service = await loadService();
    equal(service.pub, await certifiedService(pq, service.certificate, pin));
    delete process.env.QS_V2_SERVICE_FILE;
    process.env.QS_V2_SERVICE_B64 = readFileSync(leaf).toString("base64");
    equal(service.pub, (await loadService()).pub);
    if (last) check(!Buffer.from(last).equals(service.pub));
    last = service.pub;
  }
  console.log(
    "PASS encrypted service reload and two leaf certificates under one root",
  );
} finally {
  pq.destroy();
}
