import { useState } from "react";
import { hashIdentityCode, getToken } from "@/lib/auth";
type Local = { account: string };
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
  } else {
    if (!enrolled) throw Error();
    record = JSON.parse(enrolled);
  }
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
          authorization,
        },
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
          <button className="bg-primary text-primary-foreground w-full p-3">
            {action === "enroll" ? "Stage this device" : "Confirm test session"}
          </button>
        </fieldset>
        <p role="status">{message}</p>
      </form>
    </main>
  );
}
