# DATA COMPLETE MASTER RUBRIC — Quantum Group Chat (`https://grp.chat/`, `stevemoraco/qs`, Repl `quantum-shield`)
Date: Saturday Dec 12, 2026 (MST) — Locked Owner Prompts & Standing Rules from Steve Moraco (`[t1404u]`–`[t1436u]`)

## 1. Zero-Knowledge E2EE & No Scanning (`[t1404u]`)
- ZDR chat scanning and 15-day manual review are PERMANENTLY DROPPED.
- True zero-knowledge E2EE: server/operator/database/logs must NEVER see plaintext messages, prompts, media, keys, or member identities.

## 2. Singlet Kept Separate (`[t1414u]`)
- Keep Singlet (`open-singlet-initiative`) completely separate (separate repo, separate trust root, separate project).
- `grp.chat` uses standard post-quantum public/private-key rails.

## 3. HARD BAN on Phala & P-256 (`[t1417u]`)
- DROP PHALA COMPLETELY (not even opt-in).
- ZERO P-256 ANYWHERE (no P-256 in auth, passkeys/WebAuthn PRF, identity, key exchange, or TEE attestation).
- Approved inference tiers ONLY:
  1. On-device WebGPU / native Apple Metal (`$0`),
  2. BYO Localhost Bridge (`$0`),
  3. Tinfoil Confidential Compute (AMD SEV-SNP P-384 + NVIDIA NRAS ES384 + PQ KEM).
- Tinfoil live API (`TINFOIL_API_KEY` + `TINFOIL_ADMIN_KEY` in `quantum-shield` Replit secrets; $10 loaded): STRICT `< $1.00` testing spend cap.

## 4. Pricing, Stripe & Sovereign Crypto / HTTP 402 / MPP (`[t1418u]`, `[t1420u]`, `[t1421u]`)
- Pricing: **$99/month** or **$997/year ($997/year annual DEFAULT)** — stored in DB + code, NEVER env vars.
- 10-year-old Stripe account, **strict NO REFUNDS of any kind** (prominently disclosed at checkout & ToS; never store raw card data on `grp.chat` servers).
- Sovereign self-hosted crypto + agent-native `HTTP 402` (`x402`/`L402`) & `MPP` subscriptions across **Monero (XMR), Solana (SOL/USDC), Ethereum (ETH/USDC), and Bitcoin (BTC/Lightning)** with **blind unlinkable subscription vouchers**, explicit push-vs-pull dunning, FinCEN/OFAC/tax compliance, and non-Stripe fallbacks.

## 5. Full-Codebase Verifiable Blindness + Formal Proofs (`[t1425u]`, `[t1426u]`, `[t1430u]`)
- Rewrite whatever is necessary (Rust + WASM + Swift + Lean 4 + Bend 2) so the entire platform is **mathematically provably / verifiably blind** across all inference modes.
- Encode every legal, cryptographic, and blindness invariant into **Lean 4 + Bend 2 proofs** AND automated **E2E/regression tests**.
- **RAM-only temporary reveal on hold/tap/hover** (immediate zero & cover on release/blur/background; no plaintext in DOM/storage/cache).

## 6. New-Chat Security UX & Camera Guard (`[t1430u]`, `[t1432u]`)
- Top-level security toggles at new-chat creation:
  - Expiry / degradation: DEFAULT ON
  - Blind member names: DEFAULT ON
  - RAM-only hold-to-reveal: DEFAULT ON
  - **Front-facing selfie camera guard** (multi-eyeball + camera-lens + screenshot detection): **DEFAULT OFF**, configurable per chat as **Off / On for chosen duration / On forever**, PLUS an **account-wide setting** to default camera guard ON for all new chats. Must work in browser and be verified E2E.

## 7. Continuous Git, Replit Prod Sync & Final Data-Complete Certification (`[t1430u]`, `[t1431u]`, `[t1434u]`, `[t1435u]`)
- Commit incrementally with detailed commit messages explaining what changed and why.
- Push continuously to open-source GitHub (`stevemoraco/qs`) and keep Replit (`quantum-shield`) published and live prod-tested.
- Final Data-Complete Gate:
  1. Built by **GPT-6.3 Astra** (NEVER `gpt-6-astra` or `gpt-6.2-astra`; ZERO Grok Bot subagents),
  2. Red-teamed by **Fable**,
  3. Adversarial break attempts by BOTH Astra & Fable,
  4. **3–4 user E2E stress tests + tutorial videos** (text, image, and video attested inference + hold-to-reveal + lens/eyeball detection), linked up appropriately on the app/admin tutorials page,
  5. Accurate homepage copy + technical blog post on achieving **verifiable blindness**, pushed to GitHub.
- Copy this rubric to the Agent Bus and to the **top AND bottom** of `AGENTS.md` and `CLAUDE.md` in the build folder on the box and on the Repl.

---

# Repository instructions

Follow the repository-specific build and release rules in AGENTS.md.

---

# DATA COMPLETE MASTER RUBRIC — Quantum Group Chat (`https://grp.chat/`, `stevemoraco/qs`, Repl `quantum-shield`)
Date: Saturday Dec 12, 2026 (MST) — Locked Owner Prompts & Standing Rules from Steve Moraco (`[t1404u]`–`[t1436u]`)

## 1. Zero-Knowledge E2EE & No Scanning (`[t1404u]`)
- ZDR chat scanning and 15-day manual review are PERMANENTLY DROPPED.
- True zero-knowledge E2EE: server/operator/database/logs must NEVER see plaintext messages, prompts, media, keys, or member identities.

## 2. Singlet Kept Separate (`[t1414u]`)
- Keep Singlet (`open-singlet-initiative`) completely separate (separate repo, separate trust root, separate project).
- `grp.chat` uses standard post-quantum public/private-key rails.

## 3. HARD BAN on Phala & P-256 (`[t1417u]`)
- DROP PHALA COMPLETELY (not even opt-in).
- ZERO P-256 ANYWHERE (no P-256 in auth, passkeys/WebAuthn PRF, identity, key exchange, or TEE attestation).
- Approved inference tiers ONLY:
  1. On-device WebGPU / native Apple Metal (`$0`),
  2. BYO Localhost Bridge (`$0`),
  3. Tinfoil Confidential Compute (AMD SEV-SNP P-384 + NVIDIA NRAS ES384 + PQ KEM).
- Tinfoil live API (`TINFOIL_API_KEY` + `TINFOIL_ADMIN_KEY` in `quantum-shield` Replit secrets; $10 loaded): STRICT `< $1.00` testing spend cap.

## 4. Pricing, Stripe & Sovereign Crypto / HTTP 402 / MPP (`[t1418u]`, `[t1420u]`, `[t1421u]`)
- Pricing: **$99/month** or **$997/year ($997/year annual DEFAULT)** — stored in DB + code, NEVER env vars.
- 10-year-old Stripe account, **strict NO REFUNDS of any kind** (prominently disclosed at checkout & ToS; never store raw card data on `grp.chat` servers).
- Sovereign self-hosted crypto + agent-native `HTTP 402` (`x402`/`L402`) & `MPP` subscriptions across **Monero (XMR), Solana (SOL/USDC), Ethereum (ETH/USDC), and Bitcoin (BTC/Lightning)** with **blind unlinkable subscription vouchers**, explicit push-vs-pull dunning, FinCEN/OFAC/tax compliance, and non-Stripe fallbacks.

## 5. Full-Codebase Verifiable Blindness + Formal Proofs (`[t1425u]`, `[t1426u]`, `[t1430u]`)
- Rewrite whatever is necessary (Rust + WASM + Swift + Lean 4 + Bend 2) so the entire platform is **mathematically provably / verifiably blind** across all inference modes.
- Encode every legal, cryptographic, and blindness invariant into **Lean 4 + Bend 2 proofs** AND automated **E2E/regression tests**.
- **RAM-only temporary reveal on hold/tap/hover** (immediate zero & cover on release/blur/background; no plaintext in DOM/storage/cache).

## 6. New-Chat Security UX & Camera Guard (`[t1430u]`, `[t1432u]`)
- Top-level security toggles at new-chat creation:
  - Expiry / degradation: DEFAULT ON
  - Blind member names: DEFAULT ON
  - RAM-only hold-to-reveal: DEFAULT ON
  - **Front-facing selfie camera guard** (multi-eyeball + camera-lens + screenshot detection): **DEFAULT OFF**, configurable per chat as **Off / On for chosen duration / On forever**, PLUS an **account-wide setting** to default camera guard ON for all new chats. Must work in browser and be verified E2E.

## 7. Continuous Git, Replit Prod Sync & Final Data-Complete Certification (`[t1430u]`, `[t1431u]`, `[t1434u]`, `[t1435u]`)
- Commit incrementally with detailed commit messages explaining what changed and why.
- Push continuously to open-source GitHub (`stevemoraco/qs`) and keep Replit (`quantum-shield`) published and live prod-tested.
- Final Data-Complete Gate:
  1. Built by **GPT-6.3 Astra** (NEVER `gpt-6-astra` or `gpt-6.2-astra`; ZERO Grok Bot subagents),
  2. Red-teamed by **Fable**,
  3. Adversarial break attempts by BOTH Astra & Fable,
  4. **3–4 user E2E stress tests + tutorial videos** (text, image, and video attested inference + hold-to-reveal + lens/eyeball detection), linked up appropriately on the app/admin tutorials page,
  5. Accurate homepage copy + technical blog post on achieving **verifiable blindness**, pushed to GitHub.
- Copy this rubric to the Agent Bus and to the **top AND bottom** of `AGENTS.md` and `CLAUDE.md` in the build folder on the box and on the Repl.
