// Only read extension outputs. Never serialize the credential, attestation,
// signature, or public key.
import { sha256 } from "@noble/hashes/sha2.js";

// Keep the native call on the submitting event's stack, even on WebKit.
export async function passkey(
  handle: string,
  name: string,
  create: boolean,
  id?: ArrayBuffer,
) {
  const salt = (n: number) =>
    sha256(new TextEncoder().encode("grp.chat/v2/prf/1/" + handle + "/" + n));
  const [first, second] = [salt(1), salt(2)];
  const extensions = {
    prf: { eval: { first, second } },
  } as AuthenticationExtensionsClientInputs;
  const challenge = () => crypto.getRandomValues(new Uint8Array(32));
  const get = (id?: ArrayBuffer) =>
    navigator.credentials.get({
      publicKey: {
        challenge: challenge(),
        rpId: "grp.chat",
        userVerification: "required",
        extensions,
        allowCredentials: id ? [{ type: "public-key", id }] : [],
      },
    }) as Promise<PublicKeyCredential | null>;
  const cred = create
    ? ((await navigator.credentials.create({
        publicKey: {
          rp: { id: "grp.chat", name: "Quantum Group Chat" },
          user: { id: challenge(), name, displayName: name },
          challenge: challenge(),
          pubKeyCredParams: [
            { type: "public-key", alg: -8 },
            { type: "public-key", alg: -257 },
            // Steve Moraco approved Option A for local OS compatibility.
            // Only PRF bytes enter QS-AUTH-v2. No key or assertion is sent.
            { type: "public-key", alg: -7 },
          ],
          authenticatorSelection: {
            residentKey: "required",
            userVerification: "required",
          },
          attestation: "none",
          extensions,
        },
      })) as PublicKeyCredential | null)
    : await get(id);
  const output = (
    cred?.getClientExtensionResults() as {
      prf?: {
        enabled?: boolean;
        results?: { first: ArrayBuffer; second?: ArrayBuffer };
      };
    }
  )?.prf;
  if (create && cred && output?.enabled && !output.results)
    return { unlockId: cred.rawId };
  const values = output?.results;
  if (!values) throw Error();
  const a = new Uint8Array(values.first),
    b = new Uint8Array(values.second ?? new ArrayBuffer(0));
  try {
    if (a.length !== 32 || b.length !== 32 || a.every((x, i) => x === b[i]))
      throw Error();
    const material = new Uint8Array(64);
    material.set(a);
    material.set(b, 32);
    return material;
  } finally {
    a.fill(0);
    b.fill(0);
  }
}
