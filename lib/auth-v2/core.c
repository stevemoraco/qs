// SPDX-License-Identifier: MIT
#include <oqs/oqs.h>
#include <oqs/sha3.h>
#include <oqs/sha2.h>
#include <string.h>
#include <stdio.h>

// One instance per worker. Fixed scratch areas, never caller-supplied pointers.
static uint8_t pk[1357824], sk[43088], proof[49856], ss[32], msg[3200000];
static const uint8_t ctx[] = "grp.chat/login/v2";
void *area(int i) {
  void *areas[] = {pk,sk,proof,ss,msg};
  return i>=0 && i<5 ? areas[i] : NULL;
}
#define SIG(I,A) case I: \
  if(op==0) return A##_keypair(pk,sk); \
  if(op==1) return A##_sign_with_ctx_str(proof,&len,msg,n,ctx,sizeof(ctx)-1,sk) || len!=A##_length_signature; \
  if(op==2) return A##_verify_with_ctx_str(msg,n,proof,A##_length_signature,ctx,sizeof(ctx)-1,pk); \
  return -1;
#define KEM(I,A) case I: \
  if(op==0) return A##_keypair(pk,sk); \
  if(op==1) return A##_encaps(proof,ss,pk); \
  if(op==2) return A##_decaps(ss,proof,sk); \
  return -1;
int run(int i,int op,size_t n) {
  size_t len=0;
  if(n>sizeof msg) return -1;
  switch(i) {
    SIG(0,OQS_SIG_slh_dsa_pure_shake_256f)
    SIG(1,OQS_SIG_slh_dsa_pure_sha2_256f)
    SIG(2,OQS_SIG_ml_dsa_87)
    KEM(3,OQS_KEM_classic_mceliece_8192128f)
    KEM(4,OQS_KEM_frodokem_1344_shake)
    KEM(5,OQS_KEM_hqc_5)
    KEM(6,OQS_KEM_ml_kem_1024)
    case 7: OQS_SHA3_shake256(proof,64,msg,n); return 0;
    default: return -1;
  }
}

#ifdef __wasm__
__attribute__((import_module("qs"),import_name("random")))
extern void fill_random(uint8_t*,size_t);
void setup(void) { OQS_randombytes_custom_algorithm(fill_random); }
#else
// Native fixture generator only. No deterministic RNG in the WASM build.
static uint32_t state=1;
static void fixture(uint8_t *p,size_t n) {
  while(n--) { state=1664525u*state+1013904223u; *p++=state>>24; }
}
static void digest(uint8_t *p,size_t n) {
  uint8_t h[64];
  OQS_SHA2_sha512(h,p,n);
  for(int i=0;i<64;i++) printf("%02x",h[i]);
  puts("");
}
int main(void) {
  const int p[]={64,64,2592,1357824,21520,7237,1568};
  const int s[]={128,128,4896,14120,43088,32,3168};
  const int c[]={49856,49856,4627,208,21696,14421,1568};
  OQS_randombytes_custom_algorithm(fixture);
  memcpy(msg,"QS-AUTH-v2",10);
  for(int i=0;i<7;i++) {
    state=i+1;
    if(run(i,0,0)) return 1;
    digest(pk,p[i]); digest(sk,s[i]);
    if(run(i,1,10)) return 2;
    digest(proof,c[i]);
    if(i>=3) digest(ss,32);
    if(run(i,2,10)) return 3;
    if(i>=3) digest(ss,32);
  }
}
#endif
