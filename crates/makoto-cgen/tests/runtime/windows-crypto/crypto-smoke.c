/* Link the same /MT crypto.obj and static libraries as the Windows recipe.
 * Call the public host ABI for every operation, with no test-only provider. */
#include "rt_abi.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/params.h>

int mk_crypto_init(void);

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "Windows crypto line %d failed: %s\n", __LINE__, #expr); \
    exit(1); \
} } while (0)

static void hex(uint8_t *out, size_t size, const char *s) {
    size_t used = 0;
    CHECK(OPENSSL_hexstr2buf_ex(out, size, &used, s, 0) == 1 && used == size);
}

static void x25519(void) {
    /* RFC 7748 section 6.1. */
    uint8_t sk[32], peer[32], expected[32], out[33], zero[32] = {0};
    hex(sk, 32, "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a");
    hex(peer, 32, "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f");
    hex(expected, 32, "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a");
    memset(out, 0xa5, sizeof out);
    CHECK(mk_os_x25519_public(sk, 32, out, 31) == -EINVAL);
    for (size_t i = 0; i < sizeof out; ++i) CHECK(out[i] == 0xa5);
    CHECK(mk_os_x25519_public(sk, 32, out, sizeof out) == 32);
    CHECK(!memcmp(out, expected, 32) && out[32] == 0xa5);
    hex(expected, 32, "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742");
    CHECK(mk_os_x25519_shared(sk, 32, peer, 32, out, sizeof out) == 32);
    CHECK(!memcmp(out, expected, 32) && out[32] == 0xa5);
    CHECK(mk_os_x25519_shared(sk, 32, zero, 32, out, sizeof out) == -EBADMSG);
    CHECK(!memcmp(out, zero, 32) && out[32] == 0xa5);
}

static void chacha(void) {
    /* RFC 8439 section 2.8.2. */
    static const uint8_t msg[] = "Ladies and Gentlemen of the class of '99: If I could offer you "
                                 "only one tip for the future, sunscreen would be it.";
    enum { N = sizeof msg - 1 };
    uint8_t key[32], nonce[12], aad[12], tag[16], ct[N + 16], out[N + 1], zero[N] = {0};
    hex(key, 32, "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f");
    hex(nonce, 12, "070000004041424344454647");
    hex(aad, 12, "50515253c0c1c2c3c4c5c6c7");
    hex(tag, 16, "1ae10b594f09e26a7e902ecbd0600691");
    CHECK(mk_os_chacha_seal(key, 32, nonce, 12, aad, 12, 12, msg, sizeof msg, N, ct, sizeof ct) == N + 16);
    CHECK(!memcmp(ct + N, tag, 16));
    out[N] = 0xa5;
    CHECK(mk_os_chacha_open(key, 32, nonce, 12, aad, 12, 12, ct, sizeof ct, sizeof ct, out, sizeof out) == N);
    CHECK(!memcmp(msg, out, N) && out[N] == 0xa5);
    ct[N] ^= 1;
    CHECK(mk_os_chacha_open(key, 32, nonce, 12, aad, 12, 12, ct, sizeof ct, sizeof ct, out, sizeof out) == -EBADMSG);
    CHECK(!memcmp(out, zero, N) && out[N] == 0xa5);
}

static void argon2id(void) {
    /* OpenSSL evpkdf_argon2.txt, without a secret or associated data. */
    uint8_t pass[32], salt[16], out[32], expected[32];
    memset(pass, 1, sizeof pass);
    memset(salt, 2, sizeof salt);
    hex(expected, 32, "03aab965c12001c9d7d0d2de33192c0494b684bb148196d73c1df1acaf6d0c2e");
    CHECK(mk_os_argon2id(pass, 32, 32, salt, 16, 32, 3, 4, out, 32) == 32);
    CHECK(!memcmp(out, expected, 32));
    CHECK(mk_os_argon2id(pass, 32, 32, salt, 16, 31, 3, 4, out, 32) == -EINVAL);
    CHECK(!memcmp(out, expected, 32));
}

static void bls(void) {
    /* Scalar one produces the compressed hash point from host_contracts. */
    static const uint8_t dst[] = "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_AUG_";
    static const uint8_t msg[] = "abc-unused", aug[] = "aug";
    uint8_t sk[32] = {1}, out[97], expected[96];
    hex(expected, 96, "9693ed0b67848864f3b16159c3a29ce4e98601f7137c88aa241ee22483a53a8c"
                      "b7b3f94450e0c822bfb2a7a75109c0790e501bd91bf0f9e7582b869bcb1bfb24"
                      "025f2391e3dcb15690bcfaa56b657d249202809e4c836fdc445734adf739adac");
    out[96] = 0xa5;
    CHECK(mk_os_bls_sign(sk, 32, msg, sizeof msg, 3, dst, sizeof dst - 1, aug, 3, out, sizeof out) == 96);
    CHECK(!memcmp(out, expected, 96) && out[96] == 0xa5);
    sk[0] = 0;
    CHECK(mk_os_bls_sign(sk, 32, msg, sizeof msg, 3, dst, sizeof dst - 1, aug, 3, out, sizeof out) == -EINVAL);
    CHECK(!memcmp(out, expected, 96) && out[96] == 0xa5);
}

static void mlkem(void) {
    uint8_t seed[64], pub[1184], ct[1088], shared[32], out[32];
    for (size_t i = 0; i < sizeof seed; ++i) seed[i] = (uint8_t)i;
    CHECK(mk_os_mlkem768_public(seed, sizeof seed, pub, sizeof pub) == 1184);
    EVP_PKEY *key = EVP_PKEY_new_raw_public_key_ex(NULL, "ML-KEM-768", NULL, pub, sizeof pub);
    CHECK(key);
    EVP_PKEY_CTX *ctx = EVP_PKEY_CTX_new_from_pkey(NULL, key, NULL);
    size_t a = sizeof ct, b = sizeof shared;
    CHECK(ctx && EVP_PKEY_encapsulate_init(ctx, NULL) == 1);
    CHECK(EVP_PKEY_encapsulate(ctx, ct, &a, shared, &b) == 1 && a == sizeof ct && b == sizeof shared);
    EVP_PKEY_CTX_free(ctx);
    EVP_PKEY_free(key);
    CHECK(mk_os_mlkem768_decap(seed, sizeof seed, ct, a, out, sizeof out) == 32);
    CHECK(!memcmp(out, shared, 32));
    CHECK(mk_os_mlkem768_decap(seed, sizeof seed, ct, a - 1, out, sizeof out) == -EINVAL);
    CHECK(!memcmp(out, shared, 32));
}

static void mldsa(void) {
    uint8_t pub[1952], sig[3309], domain[] = "ctx", msg[] = "message";
    size_t a = sizeof pub, b = sizeof sig;
    EVP_PKEY *key = EVP_PKEY_Q_keygen(NULL, NULL, "ML-DSA-65");
    CHECK(key && EVP_PKEY_get_raw_public_key(key, pub, &a) == 1 && a == sizeof pub);
    OSSL_PARAM options[] = { OSSL_PARAM_octet_string("context-string", domain, 3), OSSL_PARAM_END };
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    CHECK(ctx && EVP_DigestSignInit_ex(ctx, NULL, NULL, NULL, NULL, key, options) == 1);
    CHECK(EVP_DigestSign(ctx, sig, &b, msg, 7) == 1 && b == sizeof sig);
    EVP_MD_CTX_free(ctx);
    EVP_PKEY_free(key);
    CHECK(mk_os_mldsa65_verify(pub, a, sig, b, domain, 3, msg, sizeof msg, 7) == 1);
    CHECK(mk_os_mldsa65_verify(pub, a, sig, b, domain, 3, msg, sizeof msg, 6) == 0);
    sig[100] ^= 1;
    CHECK(mk_os_mldsa65_verify(pub, a, sig, b, domain, 3, msg, sizeof msg, 7) == 0);
}

int main(void) {
    CHECK(mk_crypto_init() == 1);
    x25519();
    chacha();
    argon2id();
    bls();
    mlkem();
    mldsa();
    return 0;
}
