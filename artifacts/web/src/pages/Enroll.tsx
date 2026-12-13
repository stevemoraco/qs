import { useState } from "react";
import { Link } from "wouter";
import { enrollDevice, isAuthenticated, markFreshLoginVerified, setAuthHandle, setToken } from "@/lib/auth";

import AuthV2 from "./AuthV2";

export default function Enroll() {
  return import.meta.env.MODE === "auth-v2-stage" ? <AuthV2 action="enroll" /> : <LegacyEnroll />;
}

function LegacyEnroll() {
  const signedIn = isAuthenticated();
  const [usePasscode, setUsePasscode] = useState(!signedIn);
  const [pending, setPending] = useState(false);
  const [error, setError] = useState("");
  async function submit(event: React.FormEvent<HTMLFormElement>) {
    event.preventDefault();
    if (pending) return;
    const form = event.currentTarget;
    const data = new FormData(form);
    const phrase = String(data.get("phrase"));
    if (phrase !== data.get("confirm")) return setError("The two phrases must match.");
    setError("");
    setPending(true);
    try {
      const auth = await enrollDevice(String(data.get("handle")), phrase,
        usePasscode ? String(data.get("passcode")) : undefined);
      setToken(auth.token);
      setAuthHandle(auth.authHandle);
      markFreshLoginVerified();
      // Discard any cached account data before opening the verified session.
      window.location.replace("/app");
    } catch (e) {
      setError(e instanceof Error ? e.message : "Could not verify this device.");
    } finally {
      form.reset();
      setPending(false);
    }
  }

  const input = "block w-full mt-2 bg-background border border-border px-3 py-2.5 text-sm focus:border-primary";
  return (
    <main className="min-h-screen flex items-center justify-center bg-background px-4 py-10">
      <form className="w-full max-w-md border border-border bg-card/50 p-6 space-y-5 font-mono text-xs" onSubmit={submit}>
        <h1 className="text-xl font-bold">Set up a device phrase</h1>
        <p className="text-muted-foreground leading-relaxed">
          Use the browser that holds your original message keys and a permanent handle.
          This adds your first phrase login and keeps your messages and keys in place.
          Keep this browser’s site data and save your new phrase privately. You need both to sign in.
        </p>
        <fieldset disabled={pending} className="space-y-4">
          <label className="block">Handle
            <input name="handle" className={input} autoComplete="username" required pattern="[@#]?[a-zA-Z0-9][a-zA-Z0-9_\-]{1,31}" />
          </label>
          {signedIn && <label className="flex gap-2 items-center">
            <input type="checkbox" checked={usePasscode} onChange={e => setUsePasscode(e.target.checked)} />
            Use a passcode instead of a sign-in from the last 10 minutes
          </label>}
          {usePasscode && <label className="block">Existing device passcode
            <input type="password" name="passcode" className={input} autoComplete="current-password" required minLength={8} />
            <span className="block mt-2 text-muted-foreground">Only use a passcode you already set. If you have none, keep your original device signed in and retain its site data.</span>
          </label>}
          <label className="block">New device phrase · 16+ characters
            <input type="password" className={input} name="phrase" autoComplete="new-password" required minLength={16} />
          </label>
          <label className="block">Confirm new device phrase
            <input type="password" className={input} name="confirm" autoComplete="new-password" required minLength={16} />
          </label>
          {error && <p role="alert" className="text-destructive">{error}</p>}
          <button type="submit" className="w-full bg-primary text-primary-foreground py-3 disabled:opacity-50">
            {pending ? "Verifying…" : "Add phrase and verify login"}
          </button>
        </fieldset>
        <Link className="block text-center text-primary hover:underline" href={signedIn ? "/app" : "/login"}>Go back</Link>
      </form>
    </main>
  );
}
