import { useState } from "react";
import { Link, useLocation } from "wouter";
import {
  authenticateDevice,
  clearToken,
  markFreshLoginVerified,
  normalizeIdentityHandle,
  setAuthHandle,
  setLastHandle,
  setToken,
} from "@/lib/auth";

import AuthV2 from "./AuthV2";
export default function Login() {
  return <AuthV2 action="login" />;
}

export function LegacyLogin() {
  const [, navigate] = useLocation();
  const [busy, setBusy] = useState(false);
  const [error, setError] = useState("");
  async function submit(event: React.FormEvent<HTMLFormElement>) {
    event.preventDefault();
    if (busy) return;
    const data = new FormData(event.currentTarget);
    const handle = normalizeIdentityHandle(String(data.get("handle")));
    setBusy(true);
    setError("");
    try {
      const result = await authenticateDevice(
        handle,
        String(data.get("phrase")),
      );
      clearToken();
      setToken(result.token);
      setAuthHandle(result.authHandle);
      setLastHandle(handle);
      markFreshLoginVerified();
      navigate("/enroll", { replace: true });
    } catch {
      setError(
        "Sign-in failed. Check your username and device phrase on your original browser.",
      );
    } finally {
      setBusy(false);
    }
  }
  return (
    <main className="min-h-screen flex items-center justify-center bg-background p-6">
      <form
        className="w-full max-w-md border border-border bg-card p-7 space-y-5"
        onSubmit={submit}
      >
        <h1 className="text-2xl font-bold">Upgrade your legacy account</h1>
        <p>
          Sign in on your original browser with your device phrase. Next, add a
          passkey to keep using your existing message keys.
        </p>
        <fieldset disabled={busy} className="space-y-4">
          <label className="block">
            Username
            <input
              className="block w-full mt-2 border bg-background p-3"
              name="handle"
              autoComplete="username"
              autoCapitalize="none"
              required
            />
          </label>
          <label className="block">
            Device phrase
            <input
              className="block w-full mt-2 border bg-background p-3"
              name="phrase"
              type="password"
              autoComplete="current-password"
              required
            />
          </label>
          <button className="w-full bg-primary text-primary-foreground font-semibold py-3">
            {busy ? "Signing in…" : "Sign in to upgrade"}
          </button>
        </fieldset>
        <p role="status">{error}</p>
        <Link href="/login" className="text-primary">
          Sign in with a passkey
        </Link>
      </form>
    </main>
  );
}
