#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { uint8_t data[32]; } a32;
typedef struct { uint8_t data[64]; } a64;
typedef struct { uint8_t data[65]; } a65;
typedef struct { uint8_t *data; uint64_t len; } slice;

uint8_t makoto_4p256_4p256_secret_key_valid(const a32 *);
uint8_t makoto_4p256_4p256_public_key_from_secret(const a32 *, a65 *);
uint8_t makoto_4p256_4p256_sign_prehashed(const a32 *, const a32 *, const a32 *, a64 *);
uint8_t makoto_4p256_4p256_rfc6979_nonce(const a32 *, const a32 *, a32 *);
uint8_t makoto_4p256_4p256_sign_prehashed_rfc6979(const a32 *, const a32 *, a64 *);
uint8_t makoto_4p256_4p256_sign_sha256(const a32 *, const slice *, a64 *);

typedef uint64_t (*fn4)(uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t call_and_capture(uint64_t, uint64_t, uint64_t, uint64_t, void *);
uint64_t regdump[18 + 64];
#define CALL(f, a, b, c, d) call_and_capture((uint64_t)(a), (uint64_t)(b), (uint64_t)(c), (uint64_t)(d), (void *)(f))

#define AREA 65536
static uint64_t patterns[256];
static int npatterns;
static int others;

/* Compiled at -O0 with the rest of this file: buf is not initialised, so it holds what
   the previous call left below main's frame. */
__attribute__((noinline)) static int probe(const char *label) {
    volatile uint8_t buf[AREA];
    int hits = 0;
    for (int i = 0; i + 8 <= AREA; i++) {
        uint64_t w = 0;
        for (int j = 0; j < 8; j++) w |= (uint64_t)buf[i + j] << (8 * j);
        if (w == 0) continue;
        if ((i & 7) == 0 && !(w >= 0x100000000ULL && w < 0x300000000ULL)) {
            /* an aligned non-zero word that does not look like a user-space address */
            if (others < 6) printf("  other %s: %016llx at %d below the probe top\n", label, (unsigned long long)w, AREA - i);
            others++;
        }
        for (int p = 0; p < npatterns; p++) {
            if (w == patterns[p]) {
                if (hits < 8) printf("  residue %s: pattern %d at %d below the probe top\n", label, p, AREA - i);
                hits++;
            }
        }
    }
    return hits;
}

/* the caller-saved registers the library returned with (regdump[0] is the result) */
static int registers(const char *label) {
    int hits = 0;
    for (int r = 1; r < 18 + 64; r++) {
        for (int p = 0; p < npatterns; p++) {
            if (regdump[r] == patterns[p] && regdump[r] != 0) {
                if (hits < 8) printf("  register %s: pattern %d in %s%d\n", label, p,
                                     r < 18 ? "x" : "q", r < 16 ? r : (r < 18 ? 17 : (r - 18) / 2));
                hits++;
            }
        }
    }
    return hits;
}

/* clear the probe area so that each call is measured on its own */
__attribute__((noinline)) static void clear(void) {
    volatile uint8_t buf[AREA];
    for (int i = 0; i < AREA; i++) buf[i] = 0;
}

static int hexval(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }

int main(int argc, char **argv) {
    /* argv[1]: d hex, argv[2]: digest hex, argv[3]: k hex, then patterns as 16-hex words */
    a32 d, digest, k, nonce;
    a64 sig;
    a65 pub;
    for (int i = 0; i < 32; i++) {
        d.data[i] = (uint8_t)(hexval(argv[1][2 * i]) * 16 + hexval(argv[1][2 * i + 1]));
        digest.data[i] = (uint8_t)(hexval(argv[2][2 * i]) * 16 + hexval(argv[2][2 * i + 1]));
        k.data[i] = (uint8_t)(hexval(argv[3][2 * i]) * 16 + hexval(argv[3][2 * i + 1]));
    }
    for (int a = 4; a < argc && npatterns < 256; a++) {
        uint64_t w = 0;
        for (int j = 0; j < 16; j++) w = (w << 4) | (uint64_t)hexval(argv[a][j]);
        patterns[npatterns++] = w;
    }
    uint8_t msg[6] = {'s', 'a', 'm', 'p', 'l', 'e'};
    slice m = {msg, 6};
    int total = 0, regs = 0, ok = 1;
#define RUN(label, f, a, b, c, d) clear(); ok &= (int)CALL(f, a, b, c, d); total += probe(label); regs += registers(label)
    RUN("secret_key_valid", makoto_4p256_4p256_secret_key_valid, &d, 0, 0, 0);
    RUN("public_key_from_secret", makoto_4p256_4p256_public_key_from_secret, &d, &pub, 0, 0);
    RUN("sign_prehashed", makoto_4p256_4p256_sign_prehashed, &d, &digest, &k, &sig);
    RUN("rfc6979_nonce", makoto_4p256_4p256_rfc6979_nonce, &d, &digest, &nonce, 0);
    RUN("sign_prehashed_rfc6979", makoto_4p256_4p256_sign_prehashed_rfc6979, &d, &digest, &sig, 0);
    RUN("sign_sha256", makoto_4p256_4p256_sign_sha256, &d, &m, &sig, 0);
    printf("non-zero words in the probe area that are not addresses: %d\n", others);
    printf("calls %s, %d patterns, %d register residues, %d residues\n", ok ? "succeeded" : "FAILED", npatterns, regs, total);
    return ok ? 0 : 2;
}
