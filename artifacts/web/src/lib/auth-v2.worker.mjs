import { ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import {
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
    path === "login/begin" ? 72 + ciphertextSize + signatureSize : 64,
  );
}
async function wrapKey(phrase, salt, prf) {
  check(phrase.length >= 16);
  const bytes = utf(phrase);
  try {
    const base = await crypto.subtle.importKey("raw", bytes, "PBKDF2", false, [
      "deriveBits",
    ]);
    const stretched = new Uint8Array(
      await crypto.subtle.deriveBits(
        { name: "PBKDF2", salt, iterations: 600000, hash: "SHA-512" },
        base,
        256,
      ),
    );
    const combined = join(stretched, ...(prf ? [exact(prf, 32)] : []));
    try {
      const key = await crypto.subtle.importKey(
        "raw",
        combined,
        "HKDF",
        false,
        ["deriveKey"],
      );
      return await crypto.subtle.deriveKey(
        {
          name: "HKDF",
          salt,
          hash: "SHA-512",
          info: utf("grp.chat/v2/local-wrap"),
        },
        key,
        { name: "AES-GCM", length: 256 },
        false,
        ["encrypt", "decrypt"],
      );
    } finally {
      combined.fill(0);
      stretched.fill(0);
      prf?.fill(0);
    }
  } finally {
    bytes.fill(0);
  }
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
async function vault(account, write) {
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
      const req = write ? store.add(write, account) : store.get(account);
      tx.oncomplete = () => resolve(req.result);
      tx.onabort = () => reject(Error());
    });
  } finally {
    db.close();
  }
}
async function run(pq, input) {
  const { account, phrase, authorization, pin } = input;
  const id = exact(utf(account), 36);
  if (input.action === "enroll") {
    const bytes = utf(phrase);
    const material = await crypto.subtle.importKey(
      "raw",
      bytes,
      "PBKDF2",
      false,
      ["deriveBits"],
    );
    bytes.fill(0);
    const seed = new Uint8Array(
      await crypto.subtle.deriveBits(
        {
          name: "PBKDF2",
          salt: exact(input.salt, 32),
          iterations: 600000,
          hash: "SHA-256",
        },
        material,
        256,
      ),
    );
    const legacy = ml_dsa87.keygen(seed);
    seed.fill(0);
    const user = generate(pq),
      root = generate(pq, 3),
      device = random(32);
    const salt = random(32),
      aad = await manifest(id, device, user.pub, root.pub);
    const key = random(32);
    const raw = join(...user.sk);
    try {
      const wrapping = await wrapKey(phrase, salt, input.prf);
      const vaultKey = await crypto.subtle.importKey(
        "raw",
        key,
        "AES-GCM",
        false,
        ["encrypt"],
      );
      const record = await enroll(pq, id, device, user, root);
      const proof = ml_dsa87.sign(record, legacy.secretKey, {
        context: utf("grp.chat/upgrade/v2"),
      });
      await vault(account, {
        device,
        salt,
        pub: user.pub,
        root: root.pub,
        wrapped: await crypt(wrapping, key, aad, true),
        sealed: await crypt(vaultKey, raw, aad, true),
      });
      equal(
        await post(
          "enroll",
          join(record, legacy.publicKey, proof),
          authorization,
        ),
        await hash(user.pub),
      );
    } finally {
      key.fill(0);
      raw.fill(0);
      legacy.secretKey.fill(0);
      for (const sk of [...user.sk, ...root.sk]) sk.fill(0);
    }
    return;
  }
  check(input.action === "login");
  const { device, salt, pub, root, wrapped, sealed } = await vault(account);
  const m = await manifest(id, device, pub, root);
  const key = await crypt(
    await wrapKey(phrase, salt, input.prf),
    wrapped,
    m,
    false,
  );
  const vaultKey = await crypto.subtle.importKey("raw", key, "AES-GCM", false, [
    "decrypt",
  ]);
  key.fill(0);
  const raw = await crypt(vaultKey, sealed, m, false);
  let session;
  try {
    const hello = join(device, random(32));
    const challenge = await post("login/begin", hello);
    const result = await respond(
      pq,
      { pub, sk: split(raw, secretSizes) },
      m,
      await bounded(
        await fetch("/auth-v2/service.bin", {
          redirect: "error",
          cache: "force-cache",
          credentials: "omit",
        }),
        publicSize,
      ),
      pin,
      hello,
      challenge,
    );
    session = result.session;
    equal(await post("login/finish", result.packet), session.reply);
    const cid = result.packet.slice(0, 32);
    equal(
      await post("session/confirm", join(cid, await confirm(session.up, cid))),
      await confirm(session.down, cid),
    );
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
        await fetch("/auth-v2/core.wasm", {
          redirect: "error",
          credentials: "omit",
        }),
        162079,
      ),
    );
    await run(pq, data);
    self.postMessage(true);
  } catch {
    self.postMessage(false);
  } finally {
    pq?.destroy();
    self.close();
  }
};
