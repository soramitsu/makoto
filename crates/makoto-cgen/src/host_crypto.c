/* Standard cryptographic operations used by checked-native Makoto programs.
 * The caller supplies algorithm inputs, protocol framing and domain separation.
 *
 * Contracts (Kotowari 04 §9.12): every length is checked before anything is written (H1),
 * errors are -EINVAL, -EIO or -EBADMSG (H2), output is written only inside [0, k) for the
 * fixed result length k (H3), and each operation except ML-DSA-65 verification is a
 * deterministic function of its inputs (H4). Portable C over OpenSSL 3 (and blst for
 * BLS): the same source builds for every host recipe. */
#include "rt_abi.h"

#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <string.h>
#include <openssl/core_names.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/kdf.h>
#include <openssl/params.h>
#ifdef MK_BLS
#include <blst.h>
#endif

int64_t mk_os_x25519_public(const uint8_t *sk, uint64_t sklen, uint8_t *out, uint64_t cap) {
    if (sklen != 32 || cap < 32) return -EINVAL;
    EVP_PKEY *key = EVP_PKEY_new_raw_private_key_ex(NULL, "X25519", NULL, sk, 32);
    size_t len = 32;
    int ok = key && EVP_PKEY_get_raw_public_key(key, out, &len) == 1 && len == 32;
    EVP_PKEY_free(key);
    return ok ? 32 : -EIO;
}

int64_t mk_os_x25519_shared(const uint8_t *sk, uint64_t sklen, const uint8_t *pk, uint64_t pklen,
                            uint8_t *out, uint64_t cap) {
    if (sklen != 32 || pklen != 32 || cap < 32) return -EINVAL;
    EVP_PKEY *key = EVP_PKEY_new_raw_private_key_ex(NULL, "X25519", NULL, sk, 32);
    EVP_PKEY *peer = EVP_PKEY_new_raw_public_key_ex(NULL, "X25519", NULL, pk, 32);
    EVP_PKEY_CTX *ctx = key ? EVP_PKEY_CTX_new_from_pkey(NULL, key, NULL) : NULL;
    size_t len = 32;
    int ok = ctx && peer && EVP_PKEY_derive_init(ctx) == 1 && EVP_PKEY_derive_set_peer(ctx, peer) == 1
        && EVP_PKEY_derive(ctx, out, &len) == 1 && len == 32;
    EVP_PKEY_CTX_free(ctx);
    EVP_PKEY_free(peer);
    EVP_PKEY_free(key);
    if (!ok) OPENSSL_cleanse(out, 32);
    return ok ? 32 : -EBADMSG;
}

static EVP_PKEY *mlkem_from_seed(const uint8_t *seed) {
    OSSL_PARAM params[] = {
        OSSL_PARAM_octet_string(OSSL_PKEY_PARAM_ML_KEM_SEED, (void *)seed, 64), OSSL_PARAM_END
    };
    EVP_PKEY *key = NULL;
    EVP_PKEY_CTX *ctx = EVP_PKEY_CTX_new_from_name(NULL, "ML-KEM-768", NULL);
    if (!(ctx && EVP_PKEY_fromdata_init(ctx) == 1 &&
          EVP_PKEY_fromdata(ctx, &key, EVP_PKEY_KEYPAIR, params) == 1)) {
        EVP_PKEY_free(key);
        key = NULL;
    }
    EVP_PKEY_CTX_free(ctx);
    return key;
}

int64_t mk_os_mlkem768_public(const uint8_t *seed, uint64_t seedlen, uint8_t *out, uint64_t cap) {
    if (seedlen != 64 || cap < 1184) return -EINVAL;
    EVP_PKEY *key = mlkem_from_seed(seed);
    size_t len = 0;
    int ok = key && EVP_PKEY_get_octet_string_param(key, OSSL_PKEY_PARAM_PUB_KEY, out, 1184, &len)
        && len == 1184;
    EVP_PKEY_free(key);
    return ok ? 1184 : -EIO;
}

int64_t mk_os_mlkem768_decap(const uint8_t *seed, uint64_t seedlen, const uint8_t *ct, uint64_t ctlen,
                             uint8_t *out, uint64_t cap) {
    if (seedlen != 64 || ctlen != 1088 || cap < 32) return -EINVAL;
    EVP_PKEY *key = mlkem_from_seed(seed);
    EVP_PKEY_CTX *ctx = key ? EVP_PKEY_CTX_new_from_pkey(NULL, key, NULL) : NULL;
    size_t len = 32;
    int ok = ctx && EVP_PKEY_decapsulate_init(ctx, NULL) == 1
        && EVP_PKEY_decapsulate(ctx, out, &len, ct, 1088) == 1 && len == 32;
    EVP_PKEY_CTX_free(ctx);
    EVP_PKEY_free(key);
    if (!ok) OPENSSL_cleanse(out, 32);
    return ok ? 32 : -EIO;
}

int64_t mk_os_mldsa65_verify(const uint8_t *pk, uint64_t pklen, const uint8_t *sig, uint64_t siglen,
                             const uint8_t *domain, uint64_t domainlen,
                             const uint8_t *msg, uint64_t capacity, uint64_t used) {
    if (pklen != 1952 || siglen != 3309 || domainlen > 255 || used > capacity) return -EINVAL;
    OSSL_PARAM params[] = {
        OSSL_PARAM_octet_string(OSSL_PKEY_PARAM_PUB_KEY, (void *)pk, pklen), OSSL_PARAM_END
    };
    OSSL_PARAM options[] = {
        OSSL_PARAM_octet_string(OSSL_SIGNATURE_PARAM_CONTEXT_STRING, (void *)domain, domainlen),
        OSSL_PARAM_END
    };
    EVP_PKEY *key = NULL;
    EVP_PKEY_CTX *import = EVP_PKEY_CTX_new_from_name(NULL, "ML-DSA-65", NULL);
    EVP_MD_CTX *verify = EVP_MD_CTX_new();
    int result = -EIO;
    if (import && verify && EVP_PKEY_fromdata_init(import) == 1
        && EVP_PKEY_fromdata(import, &key, EVP_PKEY_PUBLIC_KEY, params) == 1
        && EVP_DigestVerifyInit_ex(verify, NULL, NULL, NULL, NULL, key, options) == 1) {
        int valid = EVP_DigestVerify(verify, sig, siglen, msg, used);
        result = valid < 0 ? -EIO : valid;
    }
    EVP_MD_CTX_free(verify);
    EVP_PKEY_free(key);
    EVP_PKEY_CTX_free(import);
    return result;
}

/* RFC 8439 ciphertext followed by its 16-byte tag. Nonces come from the caller. */
static int64_t chacha(int seal, const uint8_t *key, uint64_t keylen, const uint8_t *nonce, uint64_t noncelen,
                      const uint8_t *aad, uint64_t aadcap, uint64_t aadlen,
                      const uint8_t *data, uint64_t datacap, uint64_t used, uint8_t *out, uint64_t cap) {
    if (keylen != 32 || noncelen != 12 || aadlen > aadcap || aadlen > INT_MAX ||
        used > datacap || used > INT_MAX - 16 || (!seal && used < 16)) return -EINVAL;
    size_t body = seal ? used : used - 16;
    size_t need = seal ? body + 16 : body;
    if (need > cap) return -EINVAL;
    EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
    int len = 0, last = 0;
    int ok = ctx && EVP_CipherInit_ex(ctx, EVP_chacha20_poly1305(), NULL, key, nonce, seal) == 1
        && EVP_CipherUpdate(ctx, NULL, &len, aad, (int)aadlen) == 1
        && EVP_CipherUpdate(ctx, out, &len, data, (int)body) == 1 && len == (int)body
        && (seal || EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_SET_TAG, 16, (void *)(data + body)) == 1)
        && EVP_CipherFinal_ex(ctx, out + body, &last) == 1 && last == 0
        && (!seal || EVP_CIPHER_CTX_ctrl(ctx, EVP_CTRL_AEAD_GET_TAG, 16, out + body) == 1);
    EVP_CIPHER_CTX_free(ctx);
    if (!ok) OPENSSL_cleanse(out, need);
    return ok ? (int64_t)need : -EBADMSG;
}

#define AEAD_PARAMETERS const uint8_t *key, uint64_t keylen, const uint8_t *nonce, uint64_t noncelen, \
              const uint8_t *aad, uint64_t aadcap, uint64_t aadlen, const uint8_t *data, \
              uint64_t datacap, uint64_t used, uint8_t *out, uint64_t cap
int64_t mk_os_chacha_open(AEAD_PARAMETERS) {
    return chacha(0, key,keylen,nonce,noncelen,aad,aadcap,aadlen,data,datacap,used,out,cap);
}
int64_t mk_os_chacha_seal(AEAD_PARAMETERS) {
    return chacha(1, key,keylen,nonce,noncelen,aad,aadcap,aadlen,data,datacap,used,out,cap);
}
#undef AEAD_PARAMETERS

int64_t mk_os_argon2id(const uint8_t *pass, uint64_t passcap, uint64_t used,
                       const uint8_t *salt, uint64_t saltlen, uint32_t memory,
                       uint32_t time, uint32_t lanes, uint8_t *out, uint64_t cap) {
    if (cap < 32 || used > passcap || saltlen < 8 || time == 0 || lanes == 0
        || lanes > 0xffffff || memory < 8 * lanes) return -EINVAL;
    uint32_t version = 0x13;
    OSSL_PARAM opts[] = {
        OSSL_PARAM_octet_string(OSSL_KDF_PARAM_PASSWORD,(void *)pass,used),
        OSSL_PARAM_octet_string(OSSL_KDF_PARAM_SALT,(void *)salt,saltlen),
        OSSL_PARAM_uint32(OSSL_KDF_PARAM_ITER,&time),
        OSSL_PARAM_uint32(OSSL_KDF_PARAM_ARGON2_LANES,&lanes),
        OSSL_PARAM_uint32(OSSL_KDF_PARAM_ARGON2_MEMCOST,&memory),
        OSSL_PARAM_uint32(OSSL_KDF_PARAM_ARGON2_VERSION,&version), OSSL_PARAM_END
    };
    EVP_KDF *kdf = EVP_KDF_fetch(NULL, "ARGON2ID", NULL);
    EVP_KDF_CTX *ctx = kdf ? EVP_KDF_CTX_new(kdf) : NULL;
    int ok = ctx && EVP_KDF_derive(ctx,out,32,opts) == 1;
    EVP_KDF_CTX_free(ctx);
    EVP_KDF_free(kdf);
    if (!ok) OPENSSL_cleanse(out, 32);
    return ok ? 32 : -EIO;
}

#ifdef MK_BLS
int64_t mk_os_bls_sign(const uint8_t *sk, uint64_t sklen, const uint8_t *msg, uint64_t cap,
                       uint64_t used, const uint8_t *dst, uint64_t dstlen, const uint8_t *aug,
                       uint64_t auglen, uint8_t *out, uint64_t outcap) {
    if (sklen != 32 || used > cap || outcap < 96) return -EINVAL;
    blst_scalar scalar;
    blst_scalar_from_lendian(&scalar, sk);
    int valid = blst_sk_check(&scalar);
    if (valid) {
        blst_p2 hash, signature;
        blst_hash_to_g2(&hash, msg, used, dst, dstlen, aug, auglen);
        blst_sign_pk_in_g1(&signature, &hash, &scalar);
        blst_p2_compress(out, &signature);
    }
    OPENSSL_cleanse(&scalar, sizeof(scalar));
    return valid ? 96 : -EINVAL;
}
#endif
