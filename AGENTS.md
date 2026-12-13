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

# Repository Instructions

- When the user asks to commit and push, commit on the current branch unless they explicitly ask for a new branch, worktree, or pull request.
- Do not create local branches or worktrees for commit/push requests without explicit user approval.
- If a temporary branch is accidentally created, move the requested commit back to the original branch and delete the temporary branch before reporting completion.
- **Never start, stop, restart, kill, or replace Replit-managed server/PWA processes unless the user explicitly asks for that exact process action in the current message.** Do not run long-lived API servers, Vite dev/preview servers, Expo servers, mockup servers, `pnpm run replit:latest`, or any command that binds the app ports. Do not "verify" by taking over ports `8080`, `5173`, `22333`, `18115`, or related Replit app ports. Let Replit own process lifecycle and ports. Prefer static checks, unit/smoke scripts that do not bind shared app ports, code inspection, and short-lived tests on isolated ephemeral ports only when necessary.
- If an agent accidentally starts any long-lived server/PWA/test process, stop only the process it started and clearly report it. Do not clean up or restart unrelated Replit-managed processes.
- Runtime release/version labels should be generated from the release commit or server boot metadata in Mountain Time, not hardcoded in application UI. Use the format `vYYYY.MM.DD.hh.mmAM/PM.MDT` or `vYYYY.MM.DD.hh.mmAM/PM.MST`, for example `v2026.05.17.09.23AM.MDT`.
- When the user asks whether Replit is serving the latest PWA, do not start or restart servers. Inspect code, build artifacts, and Replit configuration only, then ask the user to use the Replit Run button if a process restart is needed.
- Do not rely on a previously built `artifacts/web/dist/public` bundle after committing. The web version badge embeds `__QS_CLIENT_COMMIT__` at Vite build time, so any commit after `pnpm --filter @workspace/web run build` requires another build before serving the PWA.
- **Never commit anything under `.github/workflows/`.** The Replit ↔ GitHub OAuth integration that powers both the Replit UI git sync *and* Codex's git sync does not hold the `workflow` scope, so any push containing a commit that adds or modifies a file under `.github/workflows/` is rejected by GitHub with `refusing to allow an OAuth App to create or update workflow ... without workflow scope`. A single such commit blocks **every** subsequent push — the Replit "Push to GitHub" button silently fails, `git push` from Codex fails, and the branch falls further behind on each new local commit. The directory is listed in `.gitignore`; if it reappears in `git status`, an agent re-added it and must remove it before committing. If a workflow-touching commit has already landed locally and is blocking push, rewrite history to strip `.github/workflows/` from the affected commits (`git filter-branch --index-filter 'git rm --cached -rf --ignore-unmatch .github/workflows' origin/main..HEAD`) before pushing; do not try to "fix" the auth from inside the Repl. GitHub Actions workflow files must be authored directly on github.com (or via a personal token that holds the `workflow` scope) — never from inside Replit/Codex.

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
