import { passkey } from "@/lib/passkey";
import {
  getToken,
  getLocalKeyPairAsync,
  hashIdentityCode,
  markFreshLoginVerified,
  setToken,
  setLastHandle,
  useVaultKeys,
} from "@/lib/auth";
export type Action = "login" | "register" | "enroll";
export async function exchange(
  action: Action,
  name: string,
  expected?: string,
  stillCurrent: () => boolean = () => true,
) {
  const handle = await hashIdentityCode(name);
  const pinHex = import.meta.env.VITE_QS_SERVICE_SHA512;
  if (location.origin !== "https://grp.chat" || !/^[a-f0-9]{128}$/.test(pinHex))
    throw Error();
  const pin = Uint8Array.from(pinHex.match(/../g) as string[], (s) =>
    parseInt(s, 16),
  );
  let account: string = crypto.randomUUID(),
    messages: (Uint8Array | null)[] | undefined,
    authorization: string | null | undefined;
  if (action === "enroll") {
    authorization = getToken();
    if (!authorization) throw Error();
    const res = await fetch("/api/auth/me", {
      headers: { authorization: "Bearer " + authorization },
      credentials: "omit",
      redirect: "error",
      cache: "no-store",
    });
    if (!res.ok) throw Error();
    account = (await res.json()).id;
    if (sessionStorage.getItem("qs.v2.active") !== "1") {
      const keys = await getLocalKeyPairAsync();
      messages = [
        keys.kemSecretKey,
        keys.kemPublicKey,
        keys.dsaSecretKey,
        keys.dsaPublicKey,
      ];
      if (messages.some((k) => !k)) throw Error();
    }
  }
  const previous =
    action === "enroll" && sessionStorage.getItem("qs.v2.active") === "1"
      ? await passkey(handle, name, false)
      : undefined;
  const prf = await passkey(handle, name, action !== "login");
  const worker = new Worker(
    new URL("../lib/auth-v2.worker.mjs", import.meta.url),
    { type: "module" },
  );
  try {
    const result = await new Promise<{
      account: string;
      token: string;
      messages: [Uint8Array, Uint8Array, Uint8Array, Uint8Array];
    }>((resolve, reject) => {
      worker.onerror = () => reject(Error());
      worker.onmessage = (e) => (e.data ? resolve(e.data) : reject(Error()));
      worker.postMessage(
        {
          action,
          handle,
          account,
          pin,
          authorization,
          messages,
          previous,
          prf,
        },
        previous ? [prf.buffer, previous.buffer] : [prf.buffer],
      );
    });
    try {
      if (expected !== undefined) {
        if (!expected || expected !== result.account)
          throw Error("The passkey belongs to another account.");
        if (!stillCurrent()) throw Error("Unlock interrupted.");
        useVaultKeys(...result.messages);
        return result.token;
      }
      useVaultKeys(...result.messages);
    } finally {
      result.messages.forEach((k) => k.fill(0));
    }

    setToken(result.token);
    setLastHandle(name);
    markFreshLoginVerified();
    return result.token;
  } finally {
    worker.terminate();
  }
}
