// Optional local wrapping only. The assertion and extension output never enter
// an HTTP request. Keep the credential ID and random input in local storage.
export async function localWrapFactor(
  credentialId: Uint8Array<ArrayBuffer>,
  input: Uint8Array<ArrayBuffer>,
) {
  if (
    location.origin !== "https://grp.chat" ||
    input.length !== 32 ||
    !credentialId.length
  )
    throw Error("Unavailable");
  const result = (await navigator.credentials.get({
    publicKey: {
      rpId: "grp.chat",
      challenge: crypto.getRandomValues(new Uint8Array(32)),
      userVerification: "required",
      allowCredentials: [
        { type: "public-key", id: credentialId, transports: ["internal"] },
      ],
      extensions: { prf: { eval: { first: input } } },
    },
  })) as PublicKeyCredential | null;
  const factor = result?.getClientExtensionResults().prf?.results?.first;
  if (
    result?.authenticatorAttachment !== "platform" ||
    !factor ||
    factor.byteLength !== 32
  )
    throw Error("Unavailable");
  return ArrayBuffer.isView(factor)
    ? new Uint8Array(factor.buffer, factor.byteOffset, factor.byteLength)
    : new Uint8Array(factor);
}

export async function createLocalFactor() {
  if (location.origin !== "https://grp.chat") throw Error("Unavailable");
  const random = () => crypto.getRandomValues(new Uint8Array(32));
  const credential = (await navigator.credentials.create({
    publicKey: {
      rp: { name: "Quantum Group Chat local vault", id: "grp.chat" },
      user: { id: random(), name: "Local vault", displayName: "Local vault" },
      challenge: random(),
      pubKeyCredParams: [{ type: "public-key", alg: -7 }],
      authenticatorSelection: {
        authenticatorAttachment: "platform",
        userVerification: "required",
      },
      extensions: { prf: {} },
      attestation: "none",
    },
  })) as PublicKeyCredential | null;
  if (
    credential?.authenticatorAttachment !== "platform" ||
    !credential.getClientExtensionResults().prf?.enabled
  )
    throw Error("Unavailable");
  return {
    credential: Array.from(new Uint8Array(credential.rawId)),
    input: Array.from(random()),
  };
}
