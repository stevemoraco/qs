# QS-AUTH-v2 sign-in

The API mounts `/api/auth/v2` alongside v1. The browser requires a pinned root and the exact origin `https://grp.chat`. Without an encrypted service leaf the API route returns 404. Do not deploy the new browser bundle before provisioning both sides and verifying legacy access.

## Passkey boundary

The browser asks for a discoverable, user-verified credential. Creation requests EdDSA or RS256. Providers that require ES256 cannot create a credential here. The client reads the [PRF extension](https://www.w3.org/TR/webauthn-3/#prf-extension) and discards the credential. It never serializes the public key, attestation or assertion, and the API has no WebAuthn verifier. Forging an assertion alone supplies neither the PRF outputs nor the post-quantum proofs. This assumes a trustworthy browser, authenticator, provider, and delivered application.

Two domain-separated SHA-256 salts bind the RP, version, and normalized handle digest. Both 32-byte outputs are required. They provide 64 bytes of input to HKDF-SHA-512, without establishing 512 bits of independent entropy. Separate labels derive a locator and a non-exportable AES-256-GCM key. Associated data includes the request and the public bundle digest. IndexedDB and PostgreSQL store the authenticated ciphertext, with the public bundle stored separately. Registration uploads the backup automatically. The server sees pseudonymous handle digests, account identifiers, public keys, device metadata and traffic. Guessable handles do not provide identity anonymity.

Some authenticators require a second prompt after creation. Each prompt requires its own tap. A different provider or a provider that does not sync the same PRF secret cannot open the vault. The synced vault represents one logical device. Adding an independent credential requires the current account root and a new passkey. All linked vaults contain the account signing root. Revocation disables a device and its sessions but cannot erase previously decrypted keys. There is no independent offline user recovery kit.

## Deployment

1. Build the pinned WASM below and apply `lib/db/migrations/manual/20261213_auth_v2.sql` transactionally after a verified database backup. Leave policy empty. V1 endpoints do not enforce a v2 floor.
2. In an offline environment supply a random 32-byte lowercase hex `QS_V2_OFFLINE_KEY` through secret custody. Run `node lib/auth-v2/custody.mjs init ROOT_PATH`. Protect the encrypted root separately from its wrapping key.
3. With the same offline key and an independent `QS_V2_SERVICE_KEY`, run `node lib/auth-v2/custody.mjs issue ROOT_PATH LEAF_PATH`. Repeat with a fresh leaf path before the 30-day certificate expires. Keep the root offline.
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

The build fetches only the pinned liboqs revision. The WASM file is generated locally. A digest mismatch fails the build and the runtime loader. Do not replace the pin to bypass a failure. Reconcile source, compiler and linker differences first. The deterministic C and JS random streams are test inputs only. Each fixture compares SHA-512 digests of complete public and private keys, signatures or ciphertexts and both KEM outputs. Native C and WASM share implementation ancestry. The separate Noble tests cover ML-KEM and all three signatures. These tests do not establish ACVP certification.

## Contract

The worker uses fixed binary HTTP records and deterministic CBOR arrays of byte strings internally. Every frame binds the suite, origin, audience and role. The device and service each have two pure SLH signatures and ML-DSA with the same native context. Each KEM direction orders McEliece, salted Frodo, HQC-5 v5.1.0 and ML-KEM. The HQC private encoding is a 32-byte seed. Alternate layouts are incompatible. The SHA-512 address covers the complete 1,390,869-byte public bundle. The client validates the leaf against the pinned service root before accepting the signed challenge.

SHAKE256 combines all four KEM secrets in each direction with the ciphertexts and public keys. HKDF-SHA-512 binds the transcript and derives independent confirmation and traffic keys. PostgreSQL consumes challenges once within 60 seconds. The browser allows up to 120 seconds of remaining lifetime for skew. Pending state is encrypted under a shared custody key. The final confirmation carries an encrypted session bearer. Subsequent application requests still use bearer authorization. The static KEM design does not provide ephemeral forward secrecy.

The browser suite uses Chromium’s CDP virtual authenticator and isolated PostgreSQL. It clears origin storage to simulate recovery with the same credential. It cannot certify physical device sync, device memory limits, or secure erasure by a JavaScript runtime. Lean and Bend cover abstract protocol properties only.
