# QS-AUTH-v2 staging protocol

This is a synthetic enrollment and session confirmation harness. The normal application does not mount the router or promote accounts. Do not point these tests at a production database. The factory in `artifacts/api-server/src/routes/auth-v2.mjs` uses a fresh authenticated owner, rate limiting, a query adapter and a provisioned service key set. Only the isolated test application supplies those dependencies. It binds loopback, intercepts browser requests and uses disposable PostgreSQL via PGlite.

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

The worker uses fixed binary HTTP records and deterministic CBOR arrays of byte strings internally. Every frame binds the suite, origin, audience and role. The device and service each have two pure SLH signatures and ML-DSA with the same native context. Each KEM direction orders McEliece, salted Frodo, HQC-5 v5.1.0 and ML-KEM. The HQC private encoding is a 32-byte seed. Alternate layouts are incompatible. The SHA-512 address covers the complete 1,390,869-byte public bundle. The client checks a direct service bundle pin supplied by the test build. It checks the signed challenge before decapsulation.

SHAKE256 compresses each framed direction including all four shared secrets, ciphertexts and public keys. HKDF-SHA-512 binds both outputs to the signed exchange and derives distinct client and server Finished and traffic keys. A final directional proof tests the keys and closes the test session. The client never receives a chat bearer credential. The 60-second PostgreSQL challenge is consumed once even on failed verification. Volatile pending state limits this prototype to one service instance.

## Promotion remains blocked

The first device uses legacy ML-DSA ownership and a recent owner session. The root in this fixture is disposable. There is no durable offline recovery certificate lifecycle, independently trusted service root, rotation, new-account flow, interrupted enrollment recovery or authenticated chat transport. The optional local PRF path requires physical device qualification. The database policy table prevents rollback of recorded floors but legacy authorization does not consult it. Never write a production floor until all admission and recovery paths enforce it. The SQL migration is manual. Preserve legacy bundles and validate history access and restore before any promotion. Require independent protocol and implementation review and real Safari results.
