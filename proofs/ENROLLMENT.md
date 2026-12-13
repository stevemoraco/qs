# First device phrase on an existing account

Open `/enroll` from **Set up login** in chat or **Existing account?** on the login screen. Use the original browser profile, a permanent handle and either a session created within ten minutes or a known existing device passcode. A passcode record alone says nothing about whether the owner knows it. A generated fallback is unsuitable as a recovery instruction.

The browser reads the current durable keyring, checks a local ML-KEM round trip and proves possession of the account's current ML-DSA message key and the separate proposed login key. Both sign the same enrollment-specific transcript with a single-use challenge bound to the session and handle. The server normalizes the existing public keys for verification only. Authenticated enrollment never accepts a client-selected replacement message bundle.

The transaction locks the account, checks that the session, non-expiring alias, key bundle and an existing active credential still belong to it, and adds one credential. It declines if any phrase credential already exists, including a revoked one. It never changes the previous credentials, messages, keys or alias. The browser saves its salt before submitting and tests ordinary login before opening chat. Keep site data and the phrase. If the response is interrupted, try the new phrase on that browser. The in-memory challenges require both requests to reach the same running API instance. An expired challenge or instance change requires a retry.

## Deployment gate

Keep the current production service available while any owner lacks a verified transition. This candidate cannot bootstrap signed-out owners who have no known passcode. A pre-cutover transition must let the owner enroll from the original browser while authenticated, without replacing the live login first. Confirm a new sign-in and access to historical encrypted content for each owner before cutover. Check the live database binding separately. An active session count or a public key of the expected size cannot certify access to a private key.

## Evidence

Build web, then on Node 24 run `pnpm --filter @workspace/scripts run test:enrollment`. The test uses Chromium and the Express router with an isolated in-memory PostgreSQL fixture. It covers fresh-session and existing-passcode enrollment, a second login, and a pre-existing encrypted envelope. No managed service or live account participates.

The Lean and Bend models treat freshness, ownership and proof verification as inputs. They check the abstract credential addition and preservation rules. They do not verify browser storage, cryptographic implementations or database code.
