import { useState } from "react";
import { Link } from "wouter";
import { plans } from "@/lib/plans";

export default function Subscription({ terms = false }: { terms?: boolean }) {
  const [selected, choose] = useState<string>(() => plans.find(p => p.isDefault)!.id);
  return (
    <main className="mx-auto max-w-lg px-6 py-16 space-y-6">
      <Link href="/" className="text-primary text-sm">← Quantum Group Chat</Link>
      <h1 className="text-3xl font-semibold">{terms ? "Subscription terms of service" : "Checkout preview"}</h1>
      <p>Paid subscriptions are unavailable during testing. No payment will be collected.</p>
      <p>Each term will be prepaid. Renewing will require a new payment. There is no automatic debit.
        Blind access vouchers are planned and are unavailable during testing.</p>
      <fieldset className="grid gap-3">
        <legend className="mb-3 text-sm text-muted-foreground">Subscription price in USD before applicable taxes</legend>
        {plans.map(plan => (
          <label key={plan.id} className="flex items-center gap-3 p-4 border border-border bg-card">
            {!terms && <input type="radio" name="period" value={plan.id}
              checked={selected === plan.id} onChange={() => choose(plan.id)} />}
            <strong>${plan.usdCents / 100}/{plan.period}</strong>
            {plan.isDefault && <span className="text-xs text-primary">Annual default</span>}
          </label>
        ))}
      </fieldset>
      <section className="border border-amber-500/60 bg-amber-500/5 p-4 space-y-2">
        <h2 className="font-bold text-amber-500">ALL SALES FINAL · NO REFUNDS</h2>
        <p>No full or partial refunds for unused time or cancellations, except where required by law.</p>
      </section>
      <Link href={terms ? "/checkout" : "/terms"} className="block text-primary underline">
        {terms ? "Review plans" : "Subscription terms of service"}
      </Link>
    </main>
  );
}
