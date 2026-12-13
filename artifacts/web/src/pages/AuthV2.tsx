import { useEffect, useRef, useState } from "react";
import { Link, useLocation } from "wouter";
import { startExchange, type Continuation, type Action } from "@/lib/auth-v2";
import { getLastHandle, normalizeIdentityHandle } from "@/lib/auth";
export default function AuthV2({ action }: { action: Action }) {
  const [, navigate] = useLocation();
  const [busy, setBusy] = useState(false),
    [error, setError] = useState("");
  const pending = useRef<Continuation | null>(null);
  const mounted = useRef(true);
  useEffect(() => {
    mounted.current = true;
    return () => {
      mounted.current = false;
      pending.current?.cancel();
    };
  }, []);
  async function submit(e: React.FormEvent<HTMLFormElement>) {
    e.preventDefault();
    if (busy) return;
    const name = normalizeIdentityHandle(
      String(new FormData(e.currentTarget).get("handle")),
    );
    setBusy(true);
    setError("");
    try {
      const result = await (pending.current?.resume() ??
        startExchange(action, name));
      pending.current = null;
      if (typeof result !== "string") {
        if (mounted.current) pending.current = result;
        else result.cancel();
        return;
      }
      if (!mounted.current) return;
      navigate("/app", { replace: true });
    } catch {
      pending.current = null;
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
              defaultValue={action === "enroll" ? (getLastHandle() ?? "") : ""}
              readOnly={!!pending.current}
              className="block w-full mt-2 border border-border bg-background px-3 py-3"
              autoComplete="username"
              autoCapitalize="none"
              required
              pattern="[@#]?[a-zA-Z0-9][a-zA-Z0-9_\-]{1,31}"
            />
          </label>
          <button className="w-full bg-primary text-primary-foreground font-semibold py-3">
            {busy ? "Verifying…" : (pending.current?.label ?? "Continue")}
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
        {action === "login" && (
          <Link className="block text-primary text-sm" href="/login/legacy">
            Legacy account? Sign in to upgrade
          </Link>
        )}
      </form>
    </main>
  );
}
