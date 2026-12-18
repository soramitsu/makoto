/* SHA-256 block compression. The caller retains its proved Makoto body for
 * targets whose compilation flags do not guarantee the ARM SHA2 extension. */
#if !defined(MK_SHA256_TEST_PORTABLE) && defined(__aarch64__) && defined(__ARM_FEATURE_SHA2) && defined(__ARM_NEON) && defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__ && (defined(__clang__) || defined(__GNUC__))
enum { mk_sha256_available = 1 };
#if defined(__clang__)
typedef uint32_t mk_sha256_words __attribute__((vector_size(16)));
typedef signed char mk_sha256_bytes __attribute__((vector_size(16)));
/* Clang's ACLE builtins use byte-vector carriers and type tag 50 (uint32x4). */
#define MK_SHA256_H(a,b,k) ((mk_sha256_words)__builtin_neon_vsha256hq_u32((mk_sha256_bytes)(a), (mk_sha256_bytes)(b), (mk_sha256_bytes)(k), 50))
#define MK_SHA256_H2(a,b,k) ((mk_sha256_words)__builtin_neon_vsha256h2q_u32((mk_sha256_bytes)(a), (mk_sha256_bytes)(b), (mk_sha256_bytes)(k), 50))
#define MK_SHA256_SU0(a,b) ((mk_sha256_words)__builtin_neon_vsha256su0q_u32((mk_sha256_bytes)(a), (mk_sha256_bytes)(b), 50))
#define MK_SHA256_SU1(a,b,c) ((mk_sha256_words)__builtin_neon_vsha256su1q_u32((mk_sha256_bytes)(a), (mk_sha256_bytes)(b), (mk_sha256_bytes)(c), 50))
#else
#include <arm_neon.h>
typedef uint32x4_t mk_sha256_words;
#define MK_SHA256_H vsha256hq_u32
#define MK_SHA256_H2 vsha256h2q_u32
#define MK_SHA256_SU0 vsha256su0q_u32
#define MK_SHA256_SU1 vsha256su1q_u32
#endif

typedef struct {
    mk_sha256_words words[4], abcd, efgh;
} mk_sha256_lane;

/* Each SHA256H/H2 pair advances the two halves of one state by four rounds. */
static inline __attribute__((always_inline)) void mk_sha256_group(mk_sha256_lane *lane, unsigned group) {
    static const mk_sha256_words k[16] = {
        {0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5},
        {0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5},
        {0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3},
        {0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174},
        {0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc},
        {0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da},
        {0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7},
        {0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967},
        {0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13},
        {0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85},
        {0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3},
        {0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070},
        {0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5},
        {0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3},
        {0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208},
        {0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2}
    };
    const unsigned slot = group % 4;
    mk_sha256_words *w = lane->words;
    if (group >= 4) {
        mk_sha256_words partial = MK_SHA256_SU0(w[slot], w[(slot + 1) % 4]);
        w[slot] = MK_SHA256_SU1(partial, w[(slot + 2) % 4], w[(slot + 3) % 4]);
    }
    mk_sha256_words wk = w[slot] + k[group];
    mk_sha256_words previous = lane->abcd;
    lane->abcd = MK_SHA256_H(lane->abcd, lane->efgh, wk);
    lane->efgh = MK_SHA256_H2(lane->efgh, previous, wk);
}

#if defined(__clang__)
#define MK_SHA256_UNROLL _Pragma("clang loop unroll(full)")
#else
#define MK_SHA256_UNROLL _Pragma("GCC unroll 16")
#endif

static inline __attribute__((unused)) void mk_sha256_block(uint32_t state[8], const uint8_t block[64]) {
    mk_sha256_lane lane;
    __builtin_memcpy(lane.words, block, sizeof lane.words);
    __builtin_memcpy(&lane.abcd, state, 16);
    __builtin_memcpy(&lane.efgh, state + 4, 16);
    mk_sha256_words initial_lo = lane.abcd, initial_hi = lane.efgh;
    for (unsigned i = 0; i < 4; ++i)
        for (unsigned j = 0; j < 4; ++j)
            lane.words[i][j] = __builtin_bswap32(lane.words[i][j]);
    MK_SHA256_UNROLL
    for (unsigned g = 0; g < 16; ++g) mk_sha256_group(&lane, g);
    lane.abcd += initial_lo;
    lane.efgh += initial_hi;
    __builtin_memcpy(state, &lane.abcd, 16);
    __builtin_memcpy(state + 4, &lane.efgh, 16);
}

/* Word inputs already have SHA numerical order. Copy the entire message
 * before storing either half of the state, including for aliased C inputs. */
static inline __attribute__((unused)) void mk_sha256_compress_words(
        uint32_t state[8], const uint32_t words[16]) {
    mk_sha256_lane lane;
    __builtin_memcpy(lane.words, words, 64);
    __builtin_memcpy(&lane.abcd, state, 16);
    __builtin_memcpy(&lane.efgh, state + 4, 16);
    mk_sha256_words lo = lane.abcd, hi = lane.efgh;
    MK_SHA256_UNROLL
    for (unsigned g = 0; g < 16; ++g) mk_sha256_group(&lane, g);
    lane.abcd += lo;
    lane.efgh += hi;
    __builtin_memcpy(state, &lane.abcd, 16);
    __builtin_memcpy(state + 4, &lane.efgh, 16);
}

static inline int mk_sha256_overlap(uintptr_t a, unsigned a_size, uintptr_t b, unsigned b_size) {
    return a <= b ? b - a < a_size : a - b < b_size;
}

/* Return the working variables, without feed-forward, after a multiple
 * of four rounds. A partial group, an out-of-contract count, or overlapping
 * inputs must follow the original schedule-then-load order instead. */
static inline __attribute__((unused)) int mk_sha256_try_prefix(
        const uint32_t state[8], uint32_t schedule[64], uint64_t count, uint32_t out[8]) {
    if (count < 16 || count > 64 || (count & 3) ||
        mk_sha256_overlap((uintptr_t)state, 32, (uintptr_t)schedule, 256)) return 0;
    mk_sha256_lane lane;
    __builtin_memcpy(lane.words, schedule, 64);
    __builtin_memcpy(&lane.abcd, state, 16);
    __builtin_memcpy(&lane.efgh, state + 4, 16);
    MK_SHA256_UNROLL
    for (unsigned g = 0; g < 16; ++g) {
        if (4 * g < count) {
            mk_sha256_group(&lane, g);
            if (g >= 4) __builtin_memcpy(schedule + 4 * g, &lane.words[g % 4], 16);
        }
    }
    __builtin_memcpy(out, &lane.abcd, 16);
    __builtin_memcpy(out + 4, &lane.efgh, 16);
    return 1;
}

/* Two independent state/word-block transitions. The second scalar call would
 * read its state and message after writing state0. Preserve that ordering even
 * for aliasing C callers. Shared input blocks are allowed. */
static inline __attribute__((always_inline, unused)) int mk_sha256_pair_words(
        uint32_t state0[8], const uint32_t block0[16], uint32_t state1[8], const uint32_t block1[16],
        int may_alias) {
    if (may_alias && (mk_sha256_overlap((uintptr_t)state0, 32, (uintptr_t)state1, 32) ||
                      mk_sha256_overlap((uintptr_t)state0, 32, (uintptr_t)block1, 64))) return 0;
    mk_sha256_lane lanes[2];
    uint32_t *states[2] = {state0, state1};
    const uint32_t *blocks[2] = {block0, block1};
    mk_sha256_words initial_lo[2], initial_hi[2];
    MK_SHA256_UNROLL
    for (unsigned l = 0; l < 2; ++l) {
        __builtin_memcpy(lanes[l].words, blocks[l], 64);
        __builtin_memcpy(&initial_lo[l], states[l], 16);
        __builtin_memcpy(&initial_hi[l], states[l] + 4, 16);
        lanes[l].abcd = initial_lo[l];
        lanes[l].efgh = initial_hi[l];
    }
    MK_SHA256_UNROLL
    for (unsigned g = 0; g < 16; ++g) {
        mk_sha256_group(&lanes[0], g);
        mk_sha256_group(&lanes[1], g);
    }
    MK_SHA256_UNROLL
    for (unsigned l = 0; l < 2; ++l) {
        lanes[l].abcd += initial_lo[l];
        lanes[l].efgh += initial_hi[l];
        __builtin_memcpy(states[l], &lanes[l].abcd, 16);
        __builtin_memcpy(states[l] + 4, &lanes[l].efgh, 16);
    }
    return 1;
}
#undef MK_SHA256_UNROLL
#undef MK_SHA256_H
#undef MK_SHA256_H2
#undef MK_SHA256_SU0
#undef MK_SHA256_SU1
#else
enum { mk_sha256_available = 0 };
#define mk_sha256_compress_words(state, words) ((void)0)
#define mk_sha256_try_prefix(state, schedule, count, out) 0
#define mk_sha256_pair_words(s0, b0, s1, b1, may_alias) 0
static inline __attribute__((unused)) void mk_sha256_block(uint32_t state[8], const uint8_t block[64]) {
    (void)state;
    (void)block;
}
#endif
