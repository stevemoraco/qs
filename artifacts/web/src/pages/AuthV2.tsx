import { useState } from "react";
import { Link, useLocation } from "wouter";
import { exchange, type Action } from "@/lib/auth-v2";
import { normalizeIdentityHandle } from "@/lib/auth";
export default function AuthV2({ action }: { action: Action }) {
  const [, navigate] = useLocation();
  const [busy, setBusy] = useState(false),
    [error, setError] = useState("");
  async function submit(e: React.FormEvent<HTMLFormElement>) {
    e.preventDefault();
    if (busy) return;
    const name = normalizeIdentityHandle(
      String(new FormData(e.currentTarget).get("handle")),
    );
    setBusy(true);
    setError("");
    try {
      await exchange(action, name);
      navigate("/app", { replace: true });
    } catch {
      setError(
        "Couldn’t verify your passkey. Check your username and use a passkey that supports PRF.",
      );
    } finally {
      setBusy(false);
    }
  }
  return (
    <main className="min-h-screen flex items-center justify-center bg-background p-6">
      <form
        onSubmit={submit}
        className="w-full max-w-md border border-border bg-card p-7 space-y-5"
      >
        <p className="font-mono text-primary text-xs uppercase tracking-widest">
          Quantum Group Chat
        </p>
        <h1 className="text-2xl font-bold">
          {
            {
              login: "Sign in",
              register: "Create your account",
              enroll: "Add a passkey",
            }[action]
          }
        </h1>
        {action === "enroll" && (
          <p>
            Use your recently signed-in browser with your original message keys.
          </p>
        )}
        <fieldset disabled={busy} className="space-y-4">
          <label className="block">
            Username
            <input
              name="handle"
              className="block w-full mt-2 border border-border bg-background px-3 py-3"
              autoComplete="username"
              autoCapitalize="none"
              required
              pattern="[@#]?[a-zA-Z0-9][a-zA-Z0-9_\-]{1,31}"
            />
          </label>
          <button className="w-full bg-primary text-primary-foreground font-semibold py-3">
            {busy ? "Verifying…" : "Continue"}
          </button>
        </fieldset>
        <p role="status" className="text-sm text-muted-foreground">
          {error || "Use your passkey to unlock your encrypted vault."}
        </p>
        <Link
          className="text-primary text-sm"
          href={action === "login" ? "/register" : "/login"}
        >
          {action === "login" ? "Create an account" : "Sign in"}
        </Link>
      </form>
    </main>
  );
}
