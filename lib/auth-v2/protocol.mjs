import { sizes, utf, hash, check, exact, equal, join, split } from "./core.mjs";
export const origin = "https://grp.chat";
const suite =
  "QS-AUTH-v2/QS-SIG3-v2/SLH-DSA-SHAKE-256f+SLH-DSA-SHA2-256f+ML-DSA-87/QS-KEM4-v2/8192128f+FrodoKEM-1344-SHAKE-salted+HQC-5-v5.1.0-seed32+ML-KEM-1024";
export const random = (n) => crypto.getRandomValues(new Uint8Array(n));
export const publicSize = 1390869,
  signatureSize = 104339,
  ciphertextSize = 37893;
export const secretSizes = sizes.map((x) => x[1]);
export const keys = (b) =>
  split(
    b,
    sizes.map((x) => x[0]),
  );
const signatures = (b) =>
  split(
    b,
    sizes.slice(0, 3).map((x) => x[2]),
  );
const ciphertexts = (b) =>
  split(
    b,
    sizes.slice(3).map((x) => x[2]),
  );
// Deterministic CBOR, restricted to short arrays of definite byte strings.
// Binary HTTP records have fixed widths. No untrusted CBOR decoder.
function frame(role, ...parts) {
  const fields = [
    utf(suite),
    utf(origin),
    utf("grp.chat"),
    utf(role),
    ...parts,
  ];
  check(fields.length < 24);
  return join(
    Uint8Array.of(128 + fields.length),
    ...fields.flatMap((b) => {
      const n = b.length;
      return [
        n < 24
          ? Uint8Array.of(64 + n)
          : n < 256
            ? Uint8Array.of(88, n)
            : n < 65536
              ? Uint8Array.of(89, n >>> 8, n)
              : Uint8Array.of(90, n >>> 24, n >>> 16, n >>> 8, n),
        b,
      ];
    }),
  );
}
export function generate(pq, count = 7) {
  const pairs = Array.from({ length: count }, (_, i) => pq.keygen(i));
  return { pub: join(...pairs.map((x) => x[0])), sk: pairs.map((x) => x[1]) };
}
export function sign(pq, sk, m) {
  return join(...[0, 1, 2].map((i) => pq.sign(i, sk[i], m)));
}
export function verify(pq, pk, m, sig) {
  const parts = signatures(sig);
  let ok = true;
  for (let i = 0; i < 3; i++)
    try {
      pq.verify(i, pk[i], m, parts[i]);
    } catch {
      ok = false;
    }
  check(ok);
}
export async function manifest(account, device, pub, root, generation = 1) {
  check(Number.isSafeInteger(generation) && generation > 0);
  return frame(
    "device/login/generation/" + generation,
    exact(account, 36),
    exact(device, 32),
    await hash(exact(pub, publicSize)),
    exact(root, 2720),
  );
}
export async function enroll(pq, account, device, user, root, generation = 1) {
  const m = await manifest(account, device, user.pub, root.pub, generation);
  return join(
    account,
    device,
    user.pub,
    root.pub,
    sign(pq, root.sk, m),
    sign(pq, user.sk, frame("possession", m)),
  );
}
export async function validateEnrollment(pq, b, generation = 1) {
  const [account, device, pub, root, cert, proof] = split(b, [
    36,
    32,
    publicSize,
    2720,
    signatureSize,
    signatureSize,
  ]);
  const m = await manifest(account, device, pub, root, generation);
  verify(pq, split(root, [64, 64, 2592]), m, cert);
  verify(pq, keys(pub), frame("possession", m), proof);
  return { account, device, pub, certificate: join(root, cert, proof), m };
}
function kem(pq, role, publicBundle, sk, ct) {
  const pk = keys(publicBundle).slice(3);
  const cs = sk ? ciphertexts(ct) : [];
  const secrets = [];
  let ok = true,
    material;
  try {
    for (let i = 0; i < 4; i++) {
      if (sk) {
        try {
          secrets.push(exact(pq.dec(i + 3, sk[i + 3], cs[i]), 32));
        } catch {
          ok = false;
        }
      } else {
        const [c, k] = pq.enc(i + 3, pk[i]);
        cs.push(c);
        secrets.push(exact(k, 32));
      }
    }
    check(ok);
    material = frame(role, ...secrets, ...cs, ...pk);
    return { ct: join(...cs), secret: pq.shake(material) };
  } finally {
    material?.fill(0);
    for (const s of secrets) s.fill(0);
  }
}
async function mac(k, m) {
  const key = await crypto.subtle.importKey(
    "raw",
    k,
    { name: "HMAC", hash: "SHA-512" },
    false,
    ["sign"],
  );
  return new Uint8Array(await crypto.subtle.sign("HMAC", key, m));
}
async function derive(a, b, t) {
  const ikm = frame("extract", a, b);
  try {
    const key = await crypto.subtle.importKey("raw", ikm, "HKDF", false, [
      "deriveBits",
    ]);
    const expand = async (role) =>
      new Uint8Array(
        await crypto.subtle.deriveBits(
          { name: "HKDF", hash: "SHA-512", salt: t, info: frame(role, t) },
          key,
          512,
        ),
      );
    const client = await expand("client Finished"),
      server = await expand("server Finished");
    try {
      const proof = await mac(client, frame("client", t));
      return {
        proof,
        reply: await mac(server, frame("server", t, proof)),
        up: await expand("client traffic"),
        down: await expand("server traffic"),
      };
    } finally {
      client.fill(0);
      server.fill(0);
    }
  } finally {
    ikm.fill(0);
    a.fill(0);
    b.fill(0);
  }
}
const transcript = async (m, server, hello, challenge) =>
  frame(
    "service challenge",
    await hash(m),
    await hash(server),
    hello,
    challenge,
  );
export async function begin(pq, service, m, pub, hello) {
  exact(hello, 64);
  const { ct, secret } = kem(pq, "device KEM", pub);
  const expires = Date.now() + 60000;
  const time = new Uint8Array(8);
  new DataView(time.buffer).setBigUint64(0, BigInt(expires));
  const challenge = join(random(32), random(32), time, ct);
  const t = await transcript(m, service.pub, hello, challenge);
  const packet = join(challenge, sign(pq, service.sk, t));
  return {
    packet,
    expires,
    secret,
    id: packet.slice(0, 32),
    binding: await hash(frame("signed challenge", t, packet)),
  };
}
export async function respond(pq, user, m, servicePub, pin, hello, packet) {
  equal(await hash(servicePub), exact(pin, 64));
  const [challenge, sig] = split(packet, [72 + ciphertextSize, signatureSize]);
  const [id, , time, ct] = split(challenge, [32, 32, 8, ciphertextSize]);
  const ttl =
    Number(new DataView(time.buffer, time.byteOffset, 8).getBigUint64(0)) -
    Date.now();
  check(ttl > 0 && ttl <= 120000);
  const t = await transcript(m, servicePub, hello, challenge);
  verify(pq, keys(servicePub), t, sig);
  const binding = await hash(frame("signed challenge", t, packet));
  const a = kem(pq, "device KEM", user.pub, user.sk, ct);
  const b = kem(pq, "service KEM", servicePub);
  const message = frame("device response", binding, b.ct);
  const proof = sign(pq, user.sk, message);
  const session = await derive(
    a.secret,
    b.secret,
    await hash(frame("exchange", message, proof)),
  );
  return { packet: join(id, b.ct, proof, session.proof), session };
}
export async function finish(pq, service, pub, binding, secret, response) {
  const [, ct, proof, tag] = split(response, [
    32,
    ciphertextSize,
    signatureSize,
    64,
  ]);
  const message = frame("device response", binding, ct);
  verify(pq, keys(pub), message, proof);
  const b = kem(pq, "service KEM", service.pub, service.sk, ct);
  const session = await derive(
    secret,
    b.secret,
    await hash(frame("exchange", message, proof)),
  );
  equal(tag, session.proof);
  return session;
}
export const confirm = (key, id) => mac(key, frame("confirm session/0", id));

export const revokeMessage = (id, device) =>
  frame("revoke", exact(id, 36), exact(device, 32));
export const serviceMessage = async (pub, until) =>
  frame(
    "service certificate",
    await hash(exact(pub, publicSize)),
    exact(until, 8),
  );
export const serviceSize = 2720 + publicSize + 8 + signatureSize;
export async function certifiedService(pq, packet, pin) {
  const [root, pub, until, sig] = split(packet, [
    2720,
    publicSize,
    8,
    signatureSize,
  ]);
  equal(await hash(root), exact(pin, 64));
  verify(
    pq,
    split(root, [64, 64, 2592]),
    await serviceMessage(pub, until),
    sig,
  );
  check(
    new DataView(until.buffer, until.byteOffset, 8).getBigUint64(0) >
      BigInt(Date.now()),
  );
  return pub;
}

export async function sessionEnvelope(down, id, bytes, seal) {
  const key = await crypto.subtle.importKey(
    "raw",
    down.subarray(0, 32),
    "AES-GCM",
    false,
    ["encrypt", "decrypt"],
  );
  const iv = seal ? random(12) : bytes.subarray(0, 12);
  const params = {
    name: "AES-GCM",
    iv,
    additionalData: frame("session bearer", id),
  };
  return seal
    ? join(iv, new Uint8Array(await crypto.subtle.encrypt(params, key, bytes)))
    : new Uint8Array(
        await crypto.subtle.decrypt(params, key, bytes.subarray(12)),
      );
}
