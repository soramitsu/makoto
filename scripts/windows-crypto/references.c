/* Public test vectors for the staged /MT provider, with no fallback backend.
 * check-crypto.py adds one main with counted octet strings from vectors.json.
 * Each string has an extra nonzero byte outside the logical input prefix. */
#include "rt_abi.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int mk_crypto_init(void);
void ChaCha20_ctr32(unsigned char *, const unsigned char *, size_t,
                    const unsigned int [8], const unsigned int [4]);

typedef struct { const uint8_t *p; size_t n; } bytes;
#define EXACT(x) (x).p, (x).n
#define PREFIX(x) (x).p, (x).n + 1, (x).n

static unsigned vector, checks;
#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "Vector %u, line %d failed: %s\n", vector, __LINE__, #expr); \
    exit(1); \
} } while (0)

enum { GUARD = 17, CAP = 1200 };
static uint8_t buffer[GUARD + CAP + GUARD];
static uint8_t *const out = buffer + GUARD;
static const uint8_t zeros[CAP] = {0};

static void check_window(const uint8_t *expected, size_t size) {
    CHECK(size <= CAP);
    CHECK(memcmp(out, expected, size) == 0);
    for (size_t i = 0; i < sizeof buffer; i++)
        if (i < GUARD || i >= GUARD + size) CHECK(buffer[i] == 0xa5);
    memset(buffer, 0xa5, sizeof buffer);
    checks++;
}

#define SUCCESS(call, answer) do { \
    CHECK((call) == (int64_t)(answer).n); \
    check_window(EXACT(answer)); \
} while (0)
#define INVALID(call) do { \
    CHECK((call) == -EINVAL); \
    check_window(zeros, 0); \
} while (0)
#define REJECT(call, n) do { \
    CHECK((call) == -EBADMSG); \
    check_window(zeros, (n)); \
} while (0)

static void x25519(bytes seed, bytes peer, bytes pub, bytes shared) {
    CHECK(seed.n == 32 && peer.n == 32 && pub.n == 32 && shared.n == 32);
    SUCCESS(mk_os_x25519_public(EXACT(seed), out, CAP), pub);
    SUCCESS(mk_os_x25519_shared(EXACT(seed), EXACT(peer), out, CAP), shared);
    INVALID(mk_os_x25519_public(seed.p, 31, out, CAP));
    INVALID(mk_os_x25519_shared(EXACT(seed), EXACT(peer), out, 31));
    uint8_t low_order[32] = {1};
    REJECT(mk_os_x25519_shared(EXACT(seed), low_order, 32, out, CAP), 32);
}

static void mlkem(bytes seed, bytes pub, bytes ct, bytes shared, bytes rejected) {
    CHECK(seed.n == 64 && pub.n == 1184 && ct.n == 1088 && shared.n == 32 && rejected.n == 32);
    SUCCESS(mk_os_mlkem768_public(EXACT(seed), out, CAP), pub);
    SUCCESS(mk_os_mlkem768_decap(EXACT(seed), EXACT(ct), out, CAP), shared);
    /* Implicit rejection produces a different, deterministic 32-byte result. */
    uint8_t changed[1088];
    memcpy(changed, EXACT(ct));
    changed[0] ^= 1;
    CHECK(memcmp(shared.p, rejected.p, 32) != 0);
    SUCCESS(mk_os_mlkem768_decap(EXACT(seed), changed, sizeof changed, out, CAP), rejected);
    INVALID(mk_os_mlkem768_public(EXACT(seed), out, 1183));
    INVALID(mk_os_mlkem768_decap(EXACT(seed), ct.p, ct.n - 1, out, CAP));
    INVALID(mk_os_mlkem768_decap(seed.p, 63, EXACT(ct), out, CAP));
}

static void mldsa(bytes pub, bytes domain, bytes msg, bytes sig) {
    CHECK(pub.n == 1952 && sig.n == 3309 && domain.n <= 255);
    uint8_t changed[3309];
    memcpy(changed, EXACT(sig));
    changed[0] ^= 1;
    CHECK(mk_os_mldsa65_verify(EXACT(pub), EXACT(sig), EXACT(domain), PREFIX(msg)) == 1);
    CHECK(mk_os_mldsa65_verify(EXACT(pub), EXACT(sig), EXACT(domain), msg.p, msg.n + 1, msg.n + 1) == 0);
    CHECK(mk_os_mldsa65_verify(EXACT(pub), changed, sig.n, EXACT(domain), PREFIX(msg)) == 0);
    CHECK(mk_os_mldsa65_verify(EXACT(pub), EXACT(sig), domain.p, domain.n ? 0 : 1, PREFIX(msg)) == 0);
    INVALID(mk_os_mldsa65_verify(EXACT(pub), EXACT(sig), zeros, 256, PREFIX(msg)));
    INVALID(mk_os_mldsa65_verify(EXACT(pub), EXACT(sig), EXACT(domain), msg.p, msg.n, msg.n + 1));
    INVALID(mk_os_mldsa65_verify(EXACT(pub), sig.p, sig.n - 1, EXACT(domain), PREFIX(msg)));
    checks += 4;
}

static void chacha(bytes key, bytes nonce, bytes msg, bytes aad, bytes sealed, bytes blocks) {
    CHECK(key.n == 32 && nonce.n == 12 && msg.n <= 257 && sealed.n == msg.n + 16 && blocks.n == 128);
    /* Exercise the actual two initial core blocks inside libcrypto.lib.
     * Windows x64 and ARM64 represent these 32-bit words little-endian. */
    unsigned int words[8], counter[4] = {0};
    memcpy(words, EXACT(key));
    memcpy(counter + 1, EXACT(nonce));
    ChaCha20_ctr32(out, zeros, blocks.n, words, counter);
    check_window(EXACT(blocks));

    SUCCESS(mk_os_chacha_seal(EXACT(key), EXACT(nonce), PREFIX(aad), PREFIX(msg), out, CAP), sealed);
    SUCCESS(mk_os_chacha_open(EXACT(key), EXACT(nonce), PREFIX(aad), PREFIX(sealed), out, CAP), msg);
    INVALID(mk_os_chacha_seal(EXACT(key), EXACT(nonce), PREFIX(aad), PREFIX(msg), out, sealed.n - 1));
    INVALID(mk_os_chacha_seal(EXACT(key), EXACT(nonce), aad.p, aad.n, aad.n + 1, PREFIX(msg), out, CAP));
    INVALID(mk_os_chacha_open(EXACT(key), EXACT(nonce), PREFIX(aad), sealed.p, sealed.n, 15, out, CAP));
    if (msg.n)
        INVALID(mk_os_chacha_open(EXACT(key), EXACT(nonce), PREFIX(aad), PREFIX(sealed), out, msg.n - 1));

    uint8_t changed[257 + 16];
    memcpy(changed, EXACT(sealed));
    changed[sealed.n - 1] ^= 1;
    REJECT(mk_os_chacha_open(EXACT(key), EXACT(nonce), PREFIX(aad),
                             changed, sealed.n, sealed.n, out, CAP), msg.n);
    REJECT(mk_os_chacha_open(EXACT(key), EXACT(nonce), aad.p, aad.n + 1, aad.n + 1,
                             PREFIX(sealed), out, CAP), msg.n);
}

static void argon(bytes pass, bytes salt, uint32_t memory, uint32_t time, uint32_t lanes, bytes tag) {
    CHECK(salt.n >= 8 && memory <= 64 && time <= 3 && lanes <= 4 && tag.n == 32);
    SUCCESS(mk_os_argon2id(PREFIX(pass), EXACT(salt), memory, time, lanes, out, CAP), tag);
    INVALID(mk_os_argon2id(PREFIX(pass), salt.p, 7, memory, time, lanes, out, CAP));
    INVALID(mk_os_argon2id(PREFIX(pass), EXACT(salt), 8 * lanes - 1, time, lanes, out, CAP));
    INVALID(mk_os_argon2id(PREFIX(pass), EXACT(salt), memory, time, lanes, out, 31));
}

static void bls(bytes sk, bytes msg, bytes dst, bytes aug, bytes sig) {
    CHECK(sk.n == 32 && sig.n == 96);
    SUCCESS(mk_os_bls_sign(EXACT(sk), PREFIX(msg), EXACT(dst), EXACT(aug), out, CAP), sig);
    INVALID(mk_os_bls_sign(EXACT(sk), PREFIX(msg), EXACT(dst), EXACT(aug), out, 95));
    INVALID(mk_os_bls_sign(zeros, 32, PREFIX(msg), EXACT(dst), EXACT(aug), out, CAP));
    INVALID(mk_os_bls_sign(EXACT(sk), msg.p, msg.n, msg.n + 1, EXACT(dst), EXACT(aug), out, CAP));
}

static void bls_boundary(uint8_t order[32]) {
    /* The most significant valid scalar is covered by an independent signature. */
    CHECK(order[0] == 1);
    INVALID(mk_os_bls_sign(order, 32, zeros, 0, 0, zeros, 1, zeros, 0, out, CAP));
    order[0]++;
    INVALID(mk_os_bls_sign(order, 32, zeros, 0, 0, zeros, 1, zeros, 0, out, CAP));
}
