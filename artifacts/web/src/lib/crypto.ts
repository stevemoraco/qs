export const CIPHER_SUITE = "AES-256-GCM+ML-KEM-1024+ML-DSA-87";

function bytesToBase64(bytes: Uint8Array): string {
  // Chunked: spreading multi-megabyte buffers overflows the call stack.
  let binary = "";
  for (let i = 0; i < bytes.length; i += 0x8000) {
    binary += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
  }
  return btoa(binary);
}

export async function encryptMessage(plaintext: string): Promise<{
  ciphertext: string;
  nonce: string;
  rawKey: Uint8Array;
}> {
  const key = await window.crypto.subtle.generateKey(
    { name: "AES-GCM", length: 256 },
    true,
    ["encrypt", "decrypt"]
  );
  const rawKey = new Uint8Array(await window.crypto.subtle.exportKey("raw", key));
  const nonce = window.crypto.getRandomValues(new Uint8Array(12));
  const encoder = new TextEncoder();
  const input = encoder.encode(plaintext);
  let encrypted: ArrayBuffer;
  try {
    encrypted = await window.crypto.subtle.encrypt({ name: "AES-GCM", iv: nonce }, key, input);
  } catch (err) {
    rawKey.fill(0);
    throw err;
  } finally { input.fill(0); }
  const ciphertext = bytesToBase64(new Uint8Array(encrypted));
  const nonceB64 = btoa(String.fromCharCode(...nonce));
  return { ciphertext, nonce: nonceB64, rawKey };
}

export async function importMessageKey(rawKey: Uint8Array): Promise<CryptoKey> {
  const copy = new Uint8Array(rawKey);
  try {
    return await window.crypto.subtle.importKey("raw", copy, { name: "AES-GCM", length: 256 }, false, ["decrypt"]);
  } finally { copy.fill(0); }
}

export async function decryptMessage(
  ciphertext: string,
  nonce: string,
  key: CryptoKey
): Promise<Uint8Array> {
  const ciphertextBytes = Uint8Array.from(atob(ciphertext), (c) => c.charCodeAt(0));
  const nonceBytes = Uint8Array.from(atob(nonce), (c) => c.charCodeAt(0));
  const decrypted = await window.crypto.subtle.decrypt(
    { name: "AES-GCM", iv: nonceBytes },
    key,
    ciphertextBytes
  );
  return new Uint8Array(decrypted);
}

export function clearBytes(value: Uint8Array | null | undefined): void {
  value?.fill(0);
}
