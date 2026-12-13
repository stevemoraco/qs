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
