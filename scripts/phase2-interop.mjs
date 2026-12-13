// Differential checks against the independently implemented JS primitives.
import { readFileSync } from "node:fs";
import { ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import {
  slh_dsa_shake_256f,
  slh_dsa_sha2_256f,
} from "@noble/post-quantum/slh-dsa.js";
import { ml_kem1024 } from "@noble/post-quantum/ml-kem.js";
import { engine, check, utf, equal } from "../lib/auth-v2/core.mjs";
const pq = await engine(
  readFileSync(new URL("../lib/auth-v2/core.wasm", import.meta.url)),
);
const options = { context: utf("grp.chat/login/v2") };
const m = utf("QS-AUTH-v2");
for (const [i, js] of [
  slh_dsa_shake_256f,
  slh_dsa_sha2_256f,
  ml_dsa87,
].entries()) {
  const [pk, sk] = pq.keygen(i);
  const s = pq.sign(i, sk, m);
  check(js.verify(s, m, pk, options));
  check(!js.verify(s, m, pk));
  pq.verify(i, pk, m, js.sign(m, sk, options));
  sk.fill(0);
}
const [pk, sk] = pq.keygen(6);
const [ct, ss] = pq.enc(6, pk);
equal(ml_kem1024.decapsulate(ct, sk), ss);
const { cipherText, sharedSecret } = ml_kem1024.encapsulate(pk);
equal(pq.dec(6, sk, cipherText), sharedSecret);
sk.fill(0);
ss.fill(0);
sharedSecret.fill(0);
pq.destroy();
console.log(
  "PASS independent JS interop for both SLH variants, ML-DSA and ML-KEM",
);
