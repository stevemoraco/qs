# Phase 1 assurance boundary

**Experimental, unqualified for production.** A correct policy model cannot certify this application. The proposed relay gets only opaque ciphertext and blinded admission artifacts. Nothing in the model constructs either primitive.

| Observer | Contract | Outstanding implementation evidence |
| --- | --- | --- |
| Relay, storage, logs, operator | No content, prompt, raw media, key material or member identities | Legacy API still processes identifiers, public keys, room membership, sessions, lookup hashes, timings and error reports. Replace these paths and check network and log traces. |
| Billing and issuer | Isolated from chat. Blinded grants only cross the boundary | No unlinkability proof or production grant implementation here. |
| Endpoint | Local keys, transient reveal and camera input | Trust browser, OS, installed build, device and user. Existing key storage and message composition still require hardening. |
| Inference | On-device, user-controlled localhost, or qualified confidential compute only | No remote profile approved. Signature validation, challenge consumption, CPU and GPU identities, certificate chains, measurement policy, trusted time and channel binding require separate evidence. |

## What can be checked

From proofs/lean run `lean Spec.lean` and `lake build`. From proofs/bend run `bend PROOF.bend --verdict` with Bend 2.0.40. The Lean file reports its axioms. Bend separates declarations and proofs.

* Lean filters arbitrary lists by data classification. A key cannot be in the resulting view. Bend checks private inputs are denied and both public classes pass. These symbolic assumptions exclude mislabeled data, correlations, network metadata and compromised clients.
* The algorithm list rejects P-256 and unknowns anywhere. P-384 belongs only to attestation. Bend collapses the approved post-quantum primitive types into one class.
* Lean checks a nonce-bound unused signed claim against a fixed profile, exact measurement and half-open validity window. Bend checks decisions on the verifier's booleans. Neither verifies a hardware quote.
* Only an authorized hold may reveal. Every stop event covers and zeros the abstract buffer, including camera loss, extra viewers, lens or capture signals. Bend reasons about each cell. No proof covers browser scheduling, immutable strings, canvas backing copies, GPU memory, physical erasure or detection accuracy.
* Each model includes successful cases. Formal refinement to browser, native, Rust and deployed services remains outstanding.

## Removal inventory and release blockers

The GitHub base a99b112 had platform authentication and local verification ceremonies plus browser push subscriptions, ECDH and VAPID. The new browser registration path uses an independent ML-DSA-87 signing seed derived from a device-local salt and phrase. A lost profile cannot recover access. Review phrase strength, offline guessing risk, migration, alias changes, legacy mobile and device-link paths and multi-instance challenge state before enabling it. No biometric guarantee is made.

Web Push and camera telemetry routes are retired. The dormant push_subscriptions schema still maps the historical p256dh column to preserve database compatibility. No database rows or tables were removed. No blocked inference provider or delayed content-review implementation was found in the tracked base. No dependency-wide, transport, platform or attestation-chain exclusion claim is made. Browser and operating-system TLS negotiation is outside this application's control. Any unqualified path prevents certification.
