import { ml_kem1024 } from "@noble/post-quantum/ml-kem.js";
import { vaultFields, sealedSize } from "../../../../lib/auth-v2/vault.mjs";
import { ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import {
  hex,
  engine,
  exact,
  equal,
  hash,
  utf,
  join,
  split,
  check,
} from "../../../../lib/auth-v2/core.mjs";
import {
  certifiedService,
  serviceSize,
  sessionEnvelope,
  generate,
  random,
  enroll,
  respond,
  manifest,
  confirm,
  secretSizes,
  origin,
  publicSize,
  signatureSize,
  ciphertextSize,
} from "../../../../lib/auth-v2/protocol.mjs";

async function bounded(res, size) {
  check(res.ok && res.body);
  const reader = res.body.getReader();
  const out = new Uint8Array(size);
  let p = 0;
  try {
    for (;;) {
      const { value, done } = await reader.read();
      if (done) break;
      check(p + value.length <= size);
      out.set(value, p);
      p += value.length;
    }
    check(p === size);
    return out;
  } finally {
    await reader.cancel();
  }
}
async function post(path, body, authorization) {
  const headers = { "Content-Type": "application/octet-stream" };
  if (authorization) headers.Authorization = "Bearer " + authorization;
  const res = await fetch("/api/auth/v2/" + path, {
    method: "POST",
    body,
    headers,
    credentials: "omit",
    cache: "no-store",
    redirect: "error",
  });
  return bounded(
    res,
    path === "vault"
      ? publicSize + sealedSize
      : path === "login/begin"
        ? 72 + ciphertextSize + signatureSize
        : path === "generation"
          ? 8
          : path === "session/confirm"
            ? 188
            : 64,
  );
}
async function crypt(key, data, aad, seal) {
  const iv = seal ? random(12) : data.subarray(0, 12);
  const params = { name: "AES-GCM", iv, additionalData: aad };
  return seal
    ? join(iv, new Uint8Array(await crypto.subtle.encrypt(params, key, data)))
    : new Uint8Array(
        await crypto.subtle.decrypt(params, key, data.subarray(12)),
      );
}
async function vault(account, write, pinOnce = false) {
  const db = await new Promise((resolve, reject) => {
    const req = indexedDB.open("qs.auth.v2", 1);
    req.onupgradeneeded = () => req.result.createObjectStore("devices");
    req.onsuccess = () => resolve(req.result);
    req.onerror = () => reject(Error());
  });
  try {
    return await new Promise((resolve, reject) => {
      const tx = db.transaction("devices", write ? "readwrite" : "readonly");
      const store = tx.objectStore("devices");
      const req =
        write && !pinOnce ? store.put(write, account) : store.get(account);
      if (pinOnce)
        req.onsuccess = () => {
          if (req.result === undefined) store.add(write, account);
          else if (req.result !== write) tx.abort();
        };
      tx.oncomplete = () => resolve(req.result);
      tx.onabort = () => reject(Error());
    });
  } finally {
    db.close();
  }
}
async function deriveVault(prf, handle) {
  const base = await crypto.subtle.importKey(
    "raw",
    exact(prf, 64),
    "HKDF",
    false,
    ["deriveKey", "deriveBits"],
  );
  prf.fill(0);
  const kdf = (role) => ({
    name: "HKDF",
    salt: handle,
    hash: "SHA-512",
    info: utf("grp.chat/v2/prf/1/" + role),
  });
  const key = await crypto.subtle.deriveKey(
    kdf("vault"),
    base,
    { name: "AES-GCM", length: 256 },
    false,
    ["encrypt", "decrypt"],
  );
  const locator = new Uint8Array(
    await crypto.subtle.deriveBits(kdf("locator"), base, 256),
  );
  const request = join(handle, locator),
    slot = hex(locator);
  const aad = async (pub) =>
    join(utf("grp.chat/v2/vault/1"), request, await hash(pub));
  return { key, request, slot, aad };
}
async function existingRoot(prf, handle, id) {
  const old = await deriveVault(prf, handle);
  const [pub, sealed] = split(await post("vault", old.request), [
    publicSize,
    sealedSize,
  ]);
  const raw = await crypt(old.key, sealed, await old.aad(pub), false);
  try {
    const [owner, , , root, ...parts] = split(raw, vaultFields);
    equal(id, owner);
    return {
      messages: parts.slice(-4).map((b) => b.slice()),
      pub: root.slice(),
      sk: parts.slice(0, 3).map((b) => b.slice()),
    };
  } finally {
    raw.fill(0);
  }
}
const publicRequest = {
  redirect: "error",
  cache: "no-store",
  credentials: "omit",
};
function digest(s) {
  check(typeof s === "string" && /^[0-9a-f]{128}$/.test(s));
  return Uint8Array.from(s.match(/../g), (b) => parseInt(b, 16));
}
async function verifyService(pq, pin) {
  let leafPin;
  if (!pin) {
    const res = await fetch("/api/auth/v2/bootstrap", publicRequest);
    check(res.ok);
    const config = await res.json();
    pin = digest(config.rootSha512);
    leafPin = digest(config.leafSha512);
  }
  const service = await certifiedService(
    pq,
    await bounded(
      await fetch("/api/auth/v2/service.bin", publicRequest),
      serviceSize,
    ),
    pin,
  );
  const actual = await hash(service);
  if (leafPin) {
    equal(actual, leafPin);
    // Serialize first use across tabs. Only signed leaf rotations under this root are accepted.
    await vault("service-root", hex(pin), true);
  }
  return { service, leafPin: leafPin ?? actual };
}
async function run(pq, input) {
  const { action, pin, authorization, prf } = input;
  const handle = exact(utf(input.handle), 64);
  const { key, request, slot, aad } = await deriveVault(prf, handle);
  const { service, leafPin } = await verifyService(pq, pin);
  let blob = await vault(slot);
  if (action !== "login") {
    check(action === "register" || action === "enroll");
    const id = exact(utf(input.account), 36),
      device = random(32);
    const root = input.previous
      ? await existingRoot(input.previous, handle, id)
      : generate(pq, 3);
    const number = input.previous
      ? await post("generation", join(id, root.pub))
      : Uint8Array.of(0, 0, 0, 0, 0, 0, 0, 1);
    const generation = Number(new DataView(number.buffer).getBigUint64(0));
    const user = generate(pq);
    let messages = root.messages ?? input.messages;
    if (action === "register") {
      const kem = ml_kem1024.keygen(),
        dsa = ml_dsa87.keygen();
      messages = [kem.secretKey, kem.publicKey, dsa.secretKey, dsa.publicKey];
    }
    const raw = join(
      id,
      device,
      number,
      root.pub,
      ...root.sk,
      ...user.sk,
      ...messages,
    );
    try {
      const record = await enroll(pq, id, device, user, root, generation);
      const sealed = exact(
        await crypt(key, raw, await aad(user.pub), true),
        sealedSize,
      );
      const [, kem, sk, dsa] = messages;
      const body = join(
        request,
        record,
        kem,
        dsa,
        sealed,
        ml_dsa87.sign(kem, sk),
      );
      const proof = ml_dsa87.sign(await hash(body), sk, {
        context: utf("grp.chat/" + action + "/v2"),
      });
      equal(
        await post(action, join(body, proof), authorization),
        await hash(user.pub),
      );
      blob = join(user.pub, sealed);
    } finally {
      raw.fill(0);
      for (const s of [...root.sk, ...user.sk, ...messages]) s.fill(0);
    }
  }
  if (!blob) blob = await post("vault", request);
  const [pub, sealed] = split(blob, [publicSize, sealedSize]);
  const raw = await crypt(key, sealed, await aad(pub), false);
  let session;
  try {
    const [id, device, number, root, ...parts] = split(raw, vaultFields);
    const generation = Number(
      new DataView(number.buffer, number.byteOffset, 8).getBigUint64(0),
    );
    const m = await manifest(id, device, pub, root, generation);
    const hello = join(device, random(32));
    const challenge = await post("login/begin", hello);
    const result = await respond(
      pq,
      { pub, sk: parts.slice(3, 3 + secretSizes.length) },
      m,
      service,
      leafPin,
      hello,
      challenge,
    );
    session = result.session;
    equal(await post("login/finish", result.packet), session.reply);
    const cid = result.packet.slice(0, 32);
    const [confirmation, envelope] = split(
      await post("session/confirm", join(cid, await confirm(session.up, cid))),
      [64, 124],
    );
    equal(confirmation, await confirm(session.down, cid));
    const bearer = await sessionEnvelope(session.down, cid, envelope, false);
    try {
      await vault(slot, blob);
      return {
        account: new TextDecoder().decode(id),
        token: new TextDecoder().decode(exact(bearer, 96)),
        messages: parts.slice(-4).map((b) => b.slice()),
      };
    } finally {
      bearer.fill(0);
    }
  } finally {
    raw.fill(0);
    session?.up.fill(0);
    session?.down.fill(0);
  }
}
// One operation per worker. Closing the worker releases the entire WASM heap.
self.onmessage = async ({ data }) => {
  self.onmessage = null;
  let pq;
  try {
    check(location.origin === origin);
    pq = await engine(
      await bounded(
        await fetch("/api/auth/v2/core.wasm", {
          redirect: "error",
          credentials: "omit",
        }),
        162079,
      ),
    );
    self.postMessage(await run(pq, data));
  } catch {
    self.postMessage(false);
  } finally {
    pq?.destroy();
    self.close();
  }
};
