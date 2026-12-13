import { passkey } from "@/lib/passkey";
import {
  getToken,
  getLocalKeyPairAsync,
  identityDigest,
  markFreshLoginVerified,
  setToken,
  setLastHandle,
  useVaultKeys,
} from "@/lib/auth";
export type Action = "login" | "register" | "enroll";
export type Continuation = {
  label: string;
  resume: () => Promise<string | Continuation>;
  cancel: () => void;
};

export async function exchange(
  action: "login",
  name: string,
  expected: string,
  stillCurrent?: () => boolean,
) {
  const token = await startExchange(action, name, expected, stillCurrent);
  if (typeof token !== "string") throw Error();
  return token;
}

export async function startExchange(
  action: Action,
  name: string,
  expected?: string,
  stillCurrent: () => boolean = () => true,
): Promise<string | Continuation> {
  const handle = identityDigest(name);
  const pinHex = import.meta.env.VITE_QS_SERVICE_SHA512;
  if (
    location.origin !== "https://grp.chat" ||
    (pinHex && !/^[a-f0-9]{128}$/.test(pinHex))
  )
    throw Error();
  const pin = pinHex
    ? Uint8Array.from(pinHex.match(/../g) as string[], (s) => parseInt(s, 16))
    : undefined;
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
  let previous: Uint8Array<ArrayBuffer> | undefined;
  function cancel() {
    if (previous?.byteLength) previous.fill(0);
    messages?.forEach((k) => k?.fill(0));
  }
  function step(
    label: string,
    create: boolean,
    id?: ArrayBuffer,
    existing = false,
  ): Continuation {
    return {
      label,
      cancel,
      async resume() {
        try {
          if (authorization && authorization !== getToken()) throw Error();
          const value = await passkey(handle, name, create, id);
          if ("unlockId" in value)
            return step("Tap to unlock passkey", false, value.unlockId);
          if (existing) {
            previous = value;
            return step("Create another passkey", true);
          }
          try {
            return await complete(value);
          } finally {
            if (value.byteLength) value.fill(0);
            cancel();
          }
        } catch (error) {
          cancel();
          throw error;
        }
      },
    };
  }
  if (action === "enroll")
    return messages
      ? step("Continue with Passkey", true)
      : step("Unlock existing passkey", false, undefined, true);
  return step("", action === "register").resume();

  async function complete(prf: Uint8Array<ArrayBuffer>) {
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
}
