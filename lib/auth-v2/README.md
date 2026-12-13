# QS-AUTH-v2 sign-in

The API mounts `/api/auth/v2` alongside v1. The browser requires the exact origin `https://grp.chat` and verifies the signed service certificate before sending enrollment or login data.

## Passkey boundary

The browser asks for a discoverable, user-verified credential. Creation offers EdDSA, RS256 and finally ES256 for providers that require that local credential container. The credential ID stays local for the optional second prompt. The client reads the [PRF extension](https://www.w3.org/TR/webauthn-3/#prf-extension) and discards the credential. It never serializes the public key, attestation or assertion, and the API has no WebAuthn verifier. Forging an assertion alone supplies neither the PRF outputs nor the post-quantum proofs. This assumes a trustworthy browser, authenticator, provider, and delivered application.

Two domain-separated SHA-256 salts bind the RP, version, and normalized handle digest. Both 32-byte outputs are required. They provide 64 bytes of input to HKDF-SHA-512, without establishing 512 bits of independent entropy. Separate labels derive a locator and a non-exportable AES-256-GCM key. Associated data includes the request and the public bundle digest. IndexedDB and PostgreSQL store the authenticated ciphertext, with the public bundle stored separately. Registration uploads the backup automatically. The server sees pseudonymous handle digests, account identifiers, public keys, device metadata and traffic. Guessable handles do not provide identity anonymity.

Some authenticators require a second prompt after creation. Each prompt requires its own tap. A different provider or a provider that does not sync the same PRF secret cannot open the vault. The synced vault represents one logical device. Adding an independent credential requires the current account root and a new passkey. All linked vaults contain the account signing root. Revocation disables a device and its sessions but cannot erase previously decrypted keys. There is no independent offline user recovery kit.

## Deployment

Apply `lib/db/migrations/manual/20261213_auth_v2.sql` transactionally. The repository includes the pinned WASM. No new Replit secrets are needed. On the first v2 request, the API locks the singleton custody table, generates the service root, a 29-day leaf and a state key, and stores them together under AES-256-GCM. The QSC2 envelope uses SHA-512 over length-prefixed UTF-8 fields, scrypt (N=65536, r=8, p=1) and HKDF-SHA-512 with the same 32-byte random salt and a distinct custody KEK label. The first successful load of an unprefixed envelope authenticates and rewraps it under the table lock. Older binaries cannot read the upgraded row. Coordinate rollout and keep a protected rollback backup. Old copies remain vulnerable to guessing at the original cost.

Keep SESSION_SECRET, HANDLE_LOOKUP_PEPPER (if present) and REPL_ID consistent across replicas and restores. REPL_ID is public context. If SESSION_SECRET is shorter than 32 UTF-8 bytes or absent, the entire DATABASE_URL is also bound when present. Without a database URL a short session secret requires a distinct lookup pepper. With a longer session secret database credential and endpoint rotations do not affect custody. Adding, removing or changing a bound input requires coordinated rewrapping with the old inputs. Expiring platform tokens, provider credentials and unrelated signing keys are excluded to avoid coupling their rotation to login availability.

Length does not prove entropy. Use random independent secrets. A predictable session secret and known remaining inputs still allow offline guessing despite scrypt. Custody does not harden other consumers of SESSION_SECRET. Unreadable custody fails closed. Renewal occurs on traffic during the final day or later. An exchange spanning rotation may require a retry.

Automatic custody puts the service root online. Access to both the database and the wrapping input permits service impersonation. Without a build pin the browser trusts the first HTTPS delivery of `/api/auth/v2/bootstrap`, checks both SHA-512 fingerprints and all three certificate signatures, then pins the verified root in IndexedDB. Clearing site data resets first-use trust. A signed leaf can rotate under that root. A build-time `VITE_QS_SERVICE_SHA512` remains an independent **root** pin and bypasses runtime discovery.

### Optional offline root

1. Apply the migration above and verify legacy access before enabling any account policy.
2. In an offline environment supply a random 32-byte lowercase hex `QS_V2_OFFLINE_KEY` through secret custody. Run `node lib/auth-v2/custody.mjs init ROOT_PATH`. Protect the encrypted root separately from its wrapping key.
3. With the same offline key and an independent `QS_V2_SERVICE_KEY`, run `node lib/auth-v2/custody.mjs issue ROOT_PATH LEAF_PATH`. Repeat with a fresh leaf path before the 29-day certificate expires. Keep the root offline.
4. Provide exactly one encrypted leaf source, either a mounted path in `QS_V2_SERVICE_FILE` or unbroken canonical base64 in `QS_V2_SERVICE_B64`. Check deployment environment size limits before choosing base64 (about 2 MiB). Provision its wrapping key and an independent persistent `QS_V2_STATE_KEY` on every API instance. Both keys use 32-byte lowercase hex. Pin the public digest from `ROOT_PATH.pin` as `QS_V2_ROOT_SHA512` on the API and `VITE_QS_SERVICE_SHA512` at web build time. Coordinate leaf changes across replicas. In-flight exchanges require the same leaf.
5. Verify a real device upgrade, synced sign-in and access to existing history before publishing. Use `/login/legacy` with the original browser, device phrase and saved message keys. After policy activation, adding a device requires a fresh v2 session and the existing passkey. Confirm the ingress supplies exactly one trusted proxy hop before relying on IP budgets.

## Reproduce

Use the repo lockfile, Node 24, pnpm 10.26.1, gcc 14, Zig 0.14.1, Ninja and CMake 4.5.1. Set CHROME_BIN if Chromium is outside the default location. Run from the repo root.

```sh
bash lib/auth-v2/rebuild.sh
pnpm --filter @workspace/scripts run test:auth-v2
(cd proofs/lean && lake build)
(cd proofs/bend && bend PROOF.bend --verdict)
```

The build fetches only the pinned liboqs revision. The script reproduces the committed WASM locally. A digest mismatch fails the build and the runtime loader. Do not replace the pin to bypass a failure. Reconcile source, compiler and linker differences first. The deterministic C and JS random streams are test inputs only. Each fixture compares SHA-512 digests of complete public and private keys, signatures or ciphertexts and both KEM outputs. Native C and WASM share implementation ancestry. The separate Noble tests cover ML-KEM and all three signatures. These tests do not establish ACVP certification.

## Contract

The worker uses fixed binary HTTP records and deterministic CBOR arrays of byte strings internally. Every frame binds the suite, origin, audience and role. The device and service each have two pure SLH signatures and ML-DSA with the same native context. Each KEM direction orders McEliece, salted Frodo, HQC-5 v5.1.0 and ML-KEM. The HQC private encoding is a 32-byte seed. Alternate layouts are incompatible. The SHA-512 address covers the complete 1,390,869-byte public bundle. The client validates the leaf against the pinned service root before accepting the signed challenge.

SHAKE256 combines all four KEM secrets in each direction with the ciphertexts and public keys. HKDF-SHA-512 binds the transcript and derives independent confirmation and traffic keys. PostgreSQL consumes challenges once within 60 seconds. The browser allows up to 120 seconds of remaining lifetime for skew. Pending state is encrypted under a shared custody key. The final confirmation carries an encrypted session bearer. Subsequent application requests still use bearer authorization. The static KEM design does not provide ephemeral forward secrecy.

The browser suite uses Chromium’s CDP virtual authenticator and isolated PostgreSQL. It clears origin storage to simulate recovery with the same credential. It cannot certify physical device sync, device memory limits, or secure erasure by a JavaScript runtime. Lean and Bend cover abstract protocol properties only.
