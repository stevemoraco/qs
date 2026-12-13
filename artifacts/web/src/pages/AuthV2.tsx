import { useState } from "react";
import { hashIdentityCode, getToken } from "@/lib/auth";
import { createLocalFactor, localWrapFactor } from "@/lib/local-prf";

type Local = {
  account: string;
  factor?: Awaited<ReturnType<typeof createLocalFactor>>;
};
async function exchange(action: "login" | "enroll", data: FormData) {
  const handle = await hashIdentityCode(String(data.get("handle")));
  const slot = "qs.v2.stage." + handle;
  const phrase = String(data.get("phrase"));
  const enrolled = localStorage.getItem(slot);
  const pinHex = import.meta.env.VITE_QS_SERVICE_SHA512;
  if (!/^[a-f0-9]{128}$/.test(pinHex) || location.origin !== "https://grp.chat")
    throw Error();
  const pin = Uint8Array.from(pinHex.match(/../g) as string[], (s) =>
    parseInt(s, 16),
  );
  let record: Local,
    authorization: string | undefined,
    salt: Uint8Array | undefined;
  if (action === "enroll") {
    if (enrolled) throw Error();
    authorization = getToken() ?? undefined;
    if (!authorization) throw Error();
    const res = await fetch("/api/auth/me", {
      headers: { authorization: "Bearer " + authorization },
      credentials: "omit",
      redirect: "error",
      cache: "no-store",
    });
    if (!res.ok) throw Error();
    record = { account: (await res.json()).id };
    salt = Uint8Array.from(
      atob(localStorage.getItem("qs.auth.v1." + handle) ?? ""),
      (c) => c.charCodeAt(0),
    );
    if (salt.length !== 32) throw Error();
    if (data.has("prf")) record.factor = await createLocalFactor();
  } else {
    if (!enrolled) throw Error();
    record = JSON.parse(enrolled);
  }
  const factor = record.factor;
  const prf = factor
    ? await localWrapFactor(
        Uint8Array.from(factor.credential),
        Uint8Array.from(factor.input),
      )
    : undefined;
  const worker = new Worker(
    new URL("../lib/auth-v2.worker.mjs", import.meta.url),
    { type: "module" },
  );
  try {
    await new Promise<void>((resolve, reject) => {
      worker.onerror = () => reject(Error());
      worker.onmessage = (e) => (e.data === true ? resolve() : reject(Error()));
      worker.postMessage(
        {
          action,
          account: record.account,
          phrase,
          salt,
          pin,
          prf,
          authorization,
        },
        prf ? [prf.buffer] : [],
      );
    });
    if (action === "enroll") localStorage.setItem(slot, JSON.stringify(record));
  } finally {
    worker.terminate();
  }
}

export default function AuthV2({ action }: { action: "login" | "enroll" }) {
  const [busy, setBusy] = useState(false);
  const [message, setMessage] = useState("");
  async function submit(e: React.FormEvent<HTMLFormElement>) {
    e.preventDefault();
    const form = e.currentTarget;
    if (busy) return;
    setBusy(true);
    setMessage(
      action === "enroll"
        ? "Creating device keys…"
        : "Checking the service and device…",
    );
    try {
      await exchange(action, new FormData(form));
      setMessage(
        action === "enroll"
          ? "Device staged. Open login to test it."
          : "Both sides confirmed the session. The test session has closed.",
      );
    } catch {
      setMessage(
        "Verification failed. Your existing account and messages are unchanged.",
      );
    } finally {
      setBusy(false);
      form.reset();
    }
  }
  return (
    <main className="min-h-screen flex items-center justify-center p-6">
      <form
        onSubmit={submit}
        className="max-w-md border bg-card p-6 space-y-5 font-mono text-sm"
      >
        <h1 className="text-xl">
          QS-AUTH-v2 · {action === "enroll" ? "Enroll" : "Sign in"}
        </h1>
        <p>
          Synthetic accounts only. This test does not open chat or change your
          sign-in policy.
        </p>
        {action === "enroll" && (
          <p>
            Use a test account signed in within the last ten minutes on its
            original browser.
          </p>
        )}
        <fieldset disabled={busy} className="space-y-4">
          <label className="block">
            Handle
            <input
              className="block w-full border p-2 bg-background"
              name="handle"
              required
              autoComplete="username"
            />
          </label>
          <label className="block">
            Device phrase
            <input
              className="block w-full border p-2 bg-background"
              type="password"
              name="phrase"
              required
              minLength={16}
              autoComplete="current-password"
            />
          </label>
          {action === "enroll" && (
            <label className="block">
              <input type="checkbox" name="prf" /> Require this device’s local
              passkey too. Losing access will lock this test vault.
            </label>
          )}
          <button className="bg-primary text-primary-foreground w-full p-3">
            {action === "enroll" ? "Stage this device" : "Confirm test session"}
          </button>
        </fieldset>
        <p role="status">{message}</p>
      </form>
    </main>
  );
}
