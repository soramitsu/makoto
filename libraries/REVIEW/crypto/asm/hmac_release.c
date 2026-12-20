/* Generated from Makoto Core. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include <string.h>
_Static_assert(CHAR_BIT == 8 && UCHAR_MAX == 255, "byte width");
_Static_assert(sizeof(uint8_t) == 1 && sizeof(uint16_t) == 2 &&
               sizeof(uint32_t) == 4 && sizeof(uint64_t) == 8, "word widths");
_Static_assert(INT64_MIN == -INT64_MAX - 1, "signed interpretation");
_Static_assert(sizeof(unsigned int) <= sizeof(uint64_t), "unsigned arithmetic promotions");
_Static_assert(sizeof(void *) == 8 && sizeof(uintptr_t) == 8 &&
               sizeof(size_t) == 8, "target pointer and length widths");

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
#if defined(__clang__)
/* After inlining, clang may attribute an unroll miss to any calling function.
   Keep optimization diagnostics visible, including in the -Werror native recipe. */
#pragma clang diagnostic warning "-Wpass-failed"
#define MK_UNROLL_LOOP _Pragma("clang loop unroll(full)")
#elif defined(__GNUC__) && __GNUC__ >= 8
#define MK_UNROLL_LOOP _Pragma("GCC unroll 64")
#else
#define MK_UNROLL_LOOP
#endif
#if defined(__clang__) || defined(__GNUC__)
#define MK_UNUSED_LOCAL __attribute__((unused))
#else
#define MK_UNUSED_LOCAL
#endif

static void mk_bulk_fill8_chunk(void *out, const void *in, size_t first, size_t count, const uint64_t *args) {
    (void)in; __builtin_memset((uint8_t *)out + first, (uint8_t)args[0], count);
}
static inline int mk_bulk_fill8(uint8_t *out, const uint8_t *in, size_t count, const uint64_t *args) {
    if (count > SIZE_MAX / sizeof(uint8_t)) return 0;
    mk_bulk_fill8_chunk(out, in, 0, count, args);
    return 1;
}
static void mk_bulk_copy8_chunk(void *out, const void *in, size_t first, size_t count, const uint64_t *args) {
    (void)args; __builtin_memcpy((uint8_t *)out + first, (const uint8_t *)in + first, count * sizeof(uint8_t));
}
static inline int mk_bulk_copy8(uint8_t *out, const uint8_t *in, size_t count, const uint64_t *args) {
    if (count > SIZE_MAX / sizeof(uint8_t)) return 0;
    uintptr_t d = (uintptr_t)out;
    uintptr_t s = (uintptr_t)in;
    if (d == s) return 1;
    if ((d > s ? d - s : s - d) < count * sizeof(uint8_t)) {
        if (d > s) return 0;
        __builtin_memmove(out, in, count * sizeof(uint8_t));
        return 1;
    }
    mk_bulk_copy8_chunk(out, in, 0, count, args);
    return 1;
}

typedef struct { uint8_t sentinel; } mk_unit;
_Static_assert(sizeof(mk_unit) == 1, "mk_unit layout");
typedef struct { uint32_t data[5]; } mk_a5_uint32_t;
_Static_assert(offsetof(mk_a5_uint32_t, data) == 0 && sizeof(mk_a5_uint32_t) == 5 * sizeof(uint32_t), "mk_a5_uint32_t layout");
typedef struct { uint8_t data[64]; } mk_a64_uint8_t;
_Static_assert(offsetof(mk_a64_uint8_t, data) == 0 && sizeof(mk_a64_uint8_t) == 64 * sizeof(uint8_t), "mk_a64_uint8_t layout");
typedef struct { mk_a5_uint32_t f0; mk_a64_uint8_t f1; uint64_t f2; } mk_s0;
_Static_assert(offsetof(mk_s0, f0) == 0, "mk_s0 layout");
typedef struct { uint8_t *data; uint64_t len; } mk_slice_uint8_t;
_Static_assert(offsetof(mk_slice_uint8_t, data) == 0 && offsetof(mk_slice_uint8_t, len) == 8 && sizeof(mk_slice_uint8_t) == 16, "mk_slice_uint8_t layout");
typedef struct { uint8_t data[20]; } mk_a20_uint8_t;
_Static_assert(offsetof(mk_a20_uint8_t, data) == 0 && sizeof(mk_a20_uint8_t) == 20 * sizeof(uint8_t), "mk_a20_uint8_t layout");
typedef struct { uint32_t data[80]; } mk_a80_uint32_t;
_Static_assert(offsetof(mk_a80_uint32_t, data) == 0 && sizeof(mk_a80_uint32_t) == 80 * sizeof(uint32_t), "mk_a80_uint32_t layout");
typedef struct { uint8_t sentinel; } mk_a0_uint8_t;
_Static_assert(sizeof(mk_a0_uint8_t) == 1, "mk_a0_uint8_t layout");
typedef struct { uint8_t data[3]; } mk_a3_uint8_t;
_Static_assert(offsetof(mk_a3_uint8_t, data) == 0 && sizeof(mk_a3_uint8_t) == 3 * sizeof(uint8_t), "mk_a3_uint8_t layout");
typedef struct { uint8_t data[56]; } mk_a56_uint8_t;
_Static_assert(offsetof(mk_a56_uint8_t, data) == 0 && sizeof(mk_a56_uint8_t) == 56 * sizeof(uint8_t), "mk_a56_uint8_t layout");
typedef struct { uint8_t data[24]; } mk_a24_uint8_t;
_Static_assert(offsetof(mk_a24_uint8_t, data) == 0 && sizeof(mk_a24_uint8_t) == 24 * sizeof(uint8_t), "mk_a24_uint8_t layout");
typedef struct { uint8_t data[36]; } mk_a36_uint8_t;
_Static_assert(offsetof(mk_a36_uint8_t, data) == 0 && sizeof(mk_a36_uint8_t) == 36 * sizeof(uint8_t), "mk_a36_uint8_t layout");
typedef struct { uint32_t data[8]; } mk_a8_uint32_t;
_Static_assert(offsetof(mk_a8_uint32_t, data) == 0 && sizeof(mk_a8_uint32_t) == 8 * sizeof(uint32_t), "mk_a8_uint32_t layout");
typedef struct { mk_a8_uint32_t f0; mk_a64_uint8_t f1; uint64_t f2; } mk_s1;
_Static_assert(offsetof(mk_s1, f0) == 0, "mk_s1 layout");
typedef struct { uint32_t data[64]; } mk_a64_uint32_t;
_Static_assert(offsetof(mk_a64_uint32_t, data) == 0 && sizeof(mk_a64_uint32_t) == 64 * sizeof(uint32_t), "mk_a64_uint32_t layout");
typedef struct { uint8_t data[32]; } mk_a32_uint8_t;
_Static_assert(offsetof(mk_a32_uint8_t, data) == 0 && sizeof(mk_a32_uint8_t) == 32 * sizeof(uint8_t), "mk_a32_uint8_t layout");
typedef struct { uint8_t data[28]; } mk_a28_uint8_t;
_Static_assert(offsetof(mk_a28_uint8_t, data) == 0 && sizeof(mk_a28_uint8_t) == 28 * sizeof(uint8_t), "mk_a28_uint8_t layout");
typedef struct { uint8_t data[55]; } mk_a55_uint8_t;
_Static_assert(offsetof(mk_a55_uint8_t, data) == 0 && sizeof(mk_a55_uint8_t) == 55 * sizeof(uint8_t), "mk_a55_uint8_t layout");
typedef struct { uint8_t data[63]; } mk_a63_uint8_t;
_Static_assert(offsetof(mk_a63_uint8_t, data) == 0 && sizeof(mk_a63_uint8_t) == 63 * sizeof(uint8_t), "mk_a63_uint8_t layout");
typedef struct { uint8_t data[65]; } mk_a65_uint8_t;
_Static_assert(offsetof(mk_a65_uint8_t, data) == 0 && sizeof(mk_a65_uint8_t) == 65 * sizeof(uint8_t), "mk_a65_uint8_t layout");
typedef struct { uint8_t data[128]; } mk_a128_uint8_t;
_Static_assert(offsetof(mk_a128_uint8_t, data) == 0 && sizeof(mk_a128_uint8_t) == 128 * sizeof(uint8_t), "mk_a128_uint8_t layout");
typedef struct { uint8_t data[2]; } mk_a2_uint8_t;
_Static_assert(offsetof(mk_a2_uint8_t, data) == 0 && sizeof(mk_a2_uint8_t) == 2 * sizeof(uint8_t), "mk_a2_uint8_t layout");
typedef struct { uint32_t tag; } mk_e2;
_Static_assert(offsetof(mk_e2, tag) == 0 && sizeof(mk_e2) == 4, "mk_e2 layout");
typedef struct { uint64_t data[8]; } mk_a8_uint64_t;
_Static_assert(offsetof(mk_a8_uint64_t, data) == 0 && sizeof(mk_a8_uint64_t) == 8 * sizeof(uint64_t), "mk_a8_uint64_t layout");
typedef struct { mk_e2 f0; mk_a8_uint64_t f1; mk_a128_uint8_t f2; uint64_t f3; uint64_t f4; } mk_s3;
_Static_assert(offsetof(mk_s3, f0) == 0, "mk_s3 layout");
typedef struct { uint64_t data[80]; } mk_a80_uint64_t;
_Static_assert(offsetof(mk_a80_uint64_t, data) == 0 && sizeof(mk_a80_uint64_t) == 80 * sizeof(uint64_t), "mk_a80_uint64_t layout");
typedef struct { uint8_t data[111]; } mk_a111_uint8_t;
_Static_assert(offsetof(mk_a111_uint8_t, data) == 0 && sizeof(mk_a111_uint8_t) == 111 * sizeof(uint8_t), "mk_a111_uint8_t layout");
typedef struct { uint8_t data[48]; } mk_a48_uint8_t;
_Static_assert(offsetof(mk_a48_uint8_t, data) == 0 && sizeof(mk_a48_uint8_t) == 48 * sizeof(uint8_t), "mk_a48_uint8_t layout");
typedef struct { uint8_t data[112]; } mk_a112_uint8_t;
_Static_assert(offsetof(mk_a112_uint8_t, data) == 0 && sizeof(mk_a112_uint8_t) == 112 * sizeof(uint8_t), "mk_a112_uint8_t layout");
typedef struct { uint8_t data[129]; } mk_a129_uint8_t;
_Static_assert(offsetof(mk_a129_uint8_t, data) == 0 && sizeof(mk_a129_uint8_t) == 129 * sizeof(uint8_t), "mk_a129_uint8_t layout");
typedef struct { uint8_t data[127]; } mk_a127_uint8_t;
_Static_assert(offsetof(mk_a127_uint8_t, data) == 0 && sizeof(mk_a127_uint8_t) == 127 * sizeof(uint8_t), "mk_a127_uint8_t layout");
typedef struct { uint8_t data[1]; } mk_a1_uint8_t;
_Static_assert(offsetof(mk_a1_uint8_t, data) == 0 && sizeof(mk_a1_uint8_t) == 1 * sizeof(uint8_t), "mk_a1_uint8_t layout");
typedef struct { uint8_t data[4]; } mk_a4_uint8_t;
_Static_assert(offsetof(mk_a4_uint8_t, data) == 0 && sizeof(mk_a4_uint8_t) == 4 * sizeof(uint8_t), "mk_a4_uint8_t layout");
typedef struct { mk_s1 f0; mk_a64_uint8_t f1; } mk_s4;
_Static_assert(offsetof(mk_s4, f0) == 0, "mk_s4 layout");
typedef struct { uint8_t data[131]; } mk_a131_uint8_t;
_Static_assert(offsetof(mk_a131_uint8_t, data) == 0 && sizeof(mk_a131_uint8_t) == 131 * sizeof(uint8_t), "mk_a131_uint8_t layout");
typedef struct { uint8_t data[54]; } mk_a54_uint8_t;
_Static_assert(offsetof(mk_a54_uint8_t, data) == 0 && sizeof(mk_a54_uint8_t) == 54 * sizeof(uint8_t), "mk_a54_uint8_t layout");
typedef struct { uint8_t data[8]; } mk_a8_uint8_t;
_Static_assert(offsetof(mk_a8_uint8_t, data) == 0 && sizeof(mk_a8_uint8_t) == 8 * sizeof(uint8_t), "mk_a8_uint8_t layout");
typedef struct { uint8_t data[31]; } mk_a31_uint8_t;
_Static_assert(offsetof(mk_a31_uint8_t, data) == 0 && sizeof(mk_a31_uint8_t) == 31 * sizeof(uint8_t), "mk_a31_uint8_t layout");
typedef struct { mk_s0 f0; mk_a64_uint8_t f1; } mk_s5;
_Static_assert(offsetof(mk_s5, f0) == 0, "mk_s5 layout");
typedef struct { uint8_t data[19]; } mk_a19_uint8_t;
_Static_assert(offsetof(mk_a19_uint8_t, data) == 0 && sizeof(mk_a19_uint8_t) == 19 * sizeof(uint8_t), "mk_a19_uint8_t layout");
typedef struct { mk_s3 f0; mk_a128_uint8_t f1; } mk_s6;
_Static_assert(offsetof(mk_s6, f0) == 0, "mk_s6 layout");

static const mk_a64_uint32_t mk_table0 = { .data = {
    UINT64_C(1116352408), UINT64_C(1899447441), UINT64_C(3049323471), UINT64_C(3921009573), UINT64_C(961987163), UINT64_C(1508970993), UINT64_C(2453635748), UINT64_C(2870763221),
    UINT64_C(3624381080), UINT64_C(310598401), UINT64_C(607225278), UINT64_C(1426881987), UINT64_C(1925078388), UINT64_C(2162078206), UINT64_C(2614888103), UINT64_C(3248222580),
    UINT64_C(3835390401), UINT64_C(4022224774), UINT64_C(264347078), UINT64_C(604807628), UINT64_C(770255983), UINT64_C(1249150122), UINT64_C(1555081692), UINT64_C(1996064986),
    UINT64_C(2554220882), UINT64_C(2821834349), UINT64_C(2952996808), UINT64_C(3210313671), UINT64_C(3336571891), UINT64_C(3584528711), UINT64_C(113926993), UINT64_C(338241895),
    UINT64_C(666307205), UINT64_C(773529912), UINT64_C(1294757372), UINT64_C(1396182291), UINT64_C(1695183700), UINT64_C(1986661051), UINT64_C(2177026350), UINT64_C(2456956037),
    UINT64_C(2730485921), UINT64_C(2820302411), UINT64_C(3259730800), UINT64_C(3345764771), UINT64_C(3516065817), UINT64_C(3600352804), UINT64_C(4094571909), UINT64_C(275423344),
    UINT64_C(430227734), UINT64_C(506948616), UINT64_C(659060556), UINT64_C(883997877), UINT64_C(958139571), UINT64_C(1322822218), UINT64_C(1537002063), UINT64_C(1747873779),
    UINT64_C(1955562222), UINT64_C(2024104815), UINT64_C(2227730452), UINT64_C(2361852424), UINT64_C(2428436474), UINT64_C(2756734187), UINT64_C(3204031479), UINT64_C(3329325298)
} };
static const mk_a80_uint64_t mk_table1 = { .data = {
    UINT64_C(4794697086780616226), UINT64_C(8158064640168781261), UINT64_C(13096744586834688815), UINT64_C(16840607885511220156), UINT64_C(4131703408338449720), UINT64_C(6480981068601479193), UINT64_C(10538285296894168987), UINT64_C(12329834152419229976),
    UINT64_C(15566598209576043074), UINT64_C(1334009975649890238), UINT64_C(2608012711638119052), UINT64_C(6128411473006802146), UINT64_C(8268148722764581231), UINT64_C(9286055187155687089), UINT64_C(11230858885718282805), UINT64_C(13951009754708518548),
    UINT64_C(16472876342353939154), UINT64_C(17275323862435702243), UINT64_C(1135362057144423861), UINT64_C(2597628984639134821), UINT64_C(3308224258029322869), UINT64_C(5365058923640841347), UINT64_C(6679025012923562964), UINT64_C(8573033837759648693),
    UINT64_C(10970295158949994411), UINT64_C(12119686244451234320), UINT64_C(12683024718118986047), UINT64_C(13788192230050041572), UINT64_C(14330467153632333762), UINT64_C(15395433587784984357), UINT64_C(489312712824947311), UINT64_C(1452737877330783856),
    UINT64_C(2861767655752347644), UINT64_C(3322285676063803686), UINT64_C(5560940570517711597), UINT64_C(5996557281743188959), UINT64_C(7280758554555802590), UINT64_C(8532644243296465576), UINT64_C(9350256976987008742), UINT64_C(10552545826968843579),
    UINT64_C(11727347734174303076), UINT64_C(12113106623233404929), UINT64_C(14000437183269869457), UINT64_C(14369950271660146224), UINT64_C(15101387698204529176), UINT64_C(15463397548674623760), UINT64_C(17586052441742319658), UINT64_C(1182934255886127544),
    UINT64_C(1847814050463011016), UINT64_C(2177327727835720531), UINT64_C(2830643537854262169), UINT64_C(3796741975233480872), UINT64_C(4115178125766777443), UINT64_C(5681478168544905931), UINT64_C(6601373596472566643), UINT64_C(7507060721942968483),
    UINT64_C(8399075790359081724), UINT64_C(8693463985226723168), UINT64_C(9568029438360202098), UINT64_C(10144078919501101548), UINT64_C(10430055236837252648), UINT64_C(11840083180663258601), UINT64_C(13761210420658862357), UINT64_C(14299343276471374635),
    UINT64_C(14566680578165727644), UINT64_C(15097957966210449927), UINT64_C(16922976911328602910), UINT64_C(17689382322260857208), UINT64_C(500013540394364858), UINT64_C(748580250866718886), UINT64_C(1242879168328830382), UINT64_C(1977374033974150939),
    UINT64_C(2944078676154940804), UINT64_C(3659926193048069267), UINT64_C(4368137639120453308), UINT64_C(4836135668995329356), UINT64_C(5532061633213252278), UINT64_C(6448918945643986474), UINT64_C(6902733635092675308), UINT64_C(7801388544844847127)
} };
static mk_unit mk_fn5(void);
static mk_s0 mk_fn6(void);
static mk_unit mk_fn7(mk_s0 *v0, mk_slice_uint8_t *v1);
static mk_a20_uint8_t mk_fn8(mk_s0 *v0);
static mk_a20_uint8_t mk_fn9(mk_slice_uint8_t *v0);
static uint32_t mk_fn10(uint32_t v0, uint32_t v1);
static mk_unit mk_fn11(mk_a5_uint32_t *v0, mk_a64_uint8_t *v1);
static mk_unit mk_fn12(mk_a64_uint8_t *v0, uint64_t v1);
static mk_unit mk_fn13(mk_a64_uint8_t *v0, uint64_t v1);
static uint64_t mk_fn14(uint64_t v0);
static mk_unit mk_fn15(void);
static mk_unit mk_fn16(void);
static mk_s1 mk_fn17(void);
static mk_unit mk_fn18(mk_a8_uint32_t *v0, mk_a64_uint8_t *v1);
static mk_unit mk_fn19(mk_s1 *v0, mk_slice_uint8_t *v1);
static mk_a32_uint8_t mk_fn20(mk_s1 *v0);
static mk_a32_uint8_t mk_fn21(mk_slice_uint8_t *v0);
static mk_a28_uint8_t mk_fn22(mk_slice_uint8_t *v0);
static uint32_t mk_fn23(uint32_t v0, uint32_t v1);
static mk_unit mk_fn24(mk_a64_uint8_t *v0, uint64_t v1);
static mk_unit mk_fn25(mk_a64_uint8_t *v0, uint64_t v1);
static mk_unit mk_fn26(void);
static mk_unit mk_fn27(void);
static mk_unit mk_fn28(void);
static mk_s3 mk_fn29(mk_e2 v0);
static uint8_t mk_fn30(mk_s3 *v0, mk_slice_uint8_t *v1, uint64_t v2);
static mk_unit mk_fn31(mk_s3 *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn32(mk_s3 *v0, mk_slice_uint8_t *v1);
static mk_a64_uint8_t mk_fn33(mk_s3 *v0);
static uint8_t mk_fn34(mk_e2 v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static uint64_t mk_fn35(uint64_t v0, uint32_t v1);
static mk_unit mk_fn36(mk_a8_uint64_t *v0, mk_a128_uint8_t *v1);
static mk_unit mk_fn37(mk_a128_uint8_t *v0, uint64_t v1);
static mk_unit mk_fn38(mk_a128_uint8_t *v0, uint64_t v1, uint64_t v2);
static mk_unit mk_fn39(void);
static mk_unit mk_fn40(void);
static mk_unit mk_fn41(void);
static mk_s4 mk_fn42(mk_slice_uint8_t *v0);
static mk_unit mk_fn43(mk_s4 *v0, mk_slice_uint8_t *v1);
static mk_a32_uint8_t mk_fn44(mk_s4 *v0);
static mk_a32_uint8_t mk_fn45(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn46(mk_s4 *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn47(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn48(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, uint64_t v2);
static uint64_t mk_fn49(uint8_t v0, uint8_t v1);
static mk_unit mk_fn50(void);
static mk_unit mk_fn51(void);
static mk_s5 mk_fn52(mk_slice_uint8_t *v0);
static mk_unit mk_fn53(mk_s5 *v0, mk_slice_uint8_t *v1);
static mk_a20_uint8_t mk_fn54(mk_s5 *v0);
static mk_a20_uint8_t mk_fn55(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn56(mk_s5 *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn57(mk_slice_uint8_t *v0, mk_a20_uint8_t *v1, uint64_t v2);
static mk_unit mk_fn58(void);
static mk_s6 mk_fn59(mk_slice_uint8_t *v0);
static mk_unit mk_fn60(mk_s6 *v0, mk_slice_uint8_t *v1);
static mk_a64_uint8_t mk_fn61(mk_s6 *v0);
static mk_a64_uint8_t mk_fn62(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn63(mk_s6 *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn64(mk_slice_uint8_t *v0, mk_a64_uint8_t *v1, uint64_t v2);
static mk_unit mk_fn65(void);

static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}

static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
}

static inline uint64_t mk_i_shr(uint64_t x, uint64_t k, unsigned width, int is_signed) {
    k &= (width - 1U) & 63U;
    if (!is_signed) return x >> k;
    uint64_t mask = mk_i_mask(width);
    uint64_t sign = (mask >> 1) + 1;
    // x ^ sign biases the signed value by 2^(width-1), a multiple of 2^k.
    // Subtracting the shifted bias recovers the floor quotient, modulo the word width.
    return (((x ^ sign) >> k) - (sign >> k)) & mask;
}

static inline uint64_t mk_i_udivrem(uint64_t a, uint64_t b, int remainder) {
    if (b == 0) return 0;
    return remainder ? a % b : a / b;
}



static mk_unit mk_fn5(void) {
    return (mk_unit){0};
}
static mk_s0 mk_fn6(void) {
    mk_a5_uint32_t v0;
    (void)&v0;
    mk_a64_uint8_t v1;
    (void)&v1;
    mk_s0 v2;
    (void)&v2;
    v0 = (mk_a5_uint32_t){ .data = { UINT64_C(1732584193), UINT64_C(4023233417), UINT64_C(2562383102), UINT64_C(271733878), UINT64_C(3285377520) } };
    v1 = (mk_a64_uint8_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v2 = (mk_s0){ v0, v1, UINT64_C(0) };
    return v2;
}
static mk_unit mk_fn7(mk_s0 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a5_uint32_t v6;
    MK_UNUSED_LOCAL mk_a64_uint8_t v7;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v8, v9, v10, v11, v12, v14, v15, v17, v18, v20, v21;
    MK_UNUSED_LOCAL uint8_t v13, v16, v19;
    v2 = (*v0).f2;
    v3 = (*v1).len;
    v4 = mk_i_narrow((uint64_t)(v3), 64);
    v5 = mk_i_narrow((uint64_t)(v2) + (uint64_t)(v4), 64);
    v6 = (*v0).f0;
    v7 = (*v0).f1;
    v8 = (*v0).f2;
    v9 = mk_i_udivrem(v8, UINT64_C(64), 1);
    v10 = mk_i_narrow((uint64_t)(v9), 64);
    v11 = UINT64_C(0);
    for (;;) {
        v12 = (*v1).len;
        v13 = ((uint64_t)(v11) < (uint64_t)(v12));
        if (!(v13)) break;
        v14 = (v10) % UINT64_C(64);
        v15 = v11;
        v16 = (*v1).data[v15];
        v7.data[v14] = v16;
        v17 = v10;
        v18 = mk_i_narrow((uint64_t)(v17) + (uint64_t)(UINT64_C(1)), 64);
        v10 = v18;
        v19 = ((v10) == (UINT64_C(64)));
        if (v19) {
            (void)mk_fn11(&(v6), &(v7));
            v10 = UINT64_C(0);
        }
        v20 = v11;
        v21 = mk_i_narrow((uint64_t)(v20) + (uint64_t)(UINT64_C(1)), 64);
        v11 = v21;
    }
    (*v0).f0 = v6;
    (*v0).f1 = v7;
    (*v0).f2 = v5;
    return (mk_unit){0};
}
static mk_a20_uint8_t mk_fn8(mk_s0 *v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a20_uint8_t v12;
    MK_UNUSED_LOCAL mk_a5_uint32_t v1;
    MK_UNUSED_LOCAL mk_a64_uint8_t v2, v9;
    MK_UNUSED_LOCAL uint32_t v16, v17, v18, v22, v23;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v6, v7, v10, v11, v13, v15, v19, v20, v21, v25, v26;
    MK_UNUSED_LOCAL uint8_t v8, v14, v24;
    v1 = (*v0).f0;
    v2 = (*v0).f1;
    v3 = (*v0).f2;
    v4 = mk_i_udivrem(v3, UINT64_C(64), 1);
    v5 = mk_i_narrow((uint64_t)(v4), 64);
    v6 = (v5) % UINT64_C(64);
    v2.data[v6] = UINT64_C(128);
    v7 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
    (void)mk_fn12(&(v2), v7);
    v8 = ((uint64_t)(v5) >= (uint64_t)(UINT64_C(56)));
    if (v8) {
        (void)mk_fn11(&(v1), &(v2));
        for (size_t i = 0; i < 64; ++i) {
            v9.data[i] = UINT64_C(0);
        }
        v2 = v9;
    }
    v10 = (*v0).f2;
    v11 = mk_fn14(v10);
    (void)mk_fn13(&(v2), v11);
    (void)mk_fn11(&(v1), &(v2));
    for (size_t i = 0; i < 20; ++i) {
        v12.data[i] = UINT64_C(0);
    }
    v13 = UINT64_C(0);
    for (;;) {
        v14 = ((uint64_t)(v13) < (uint64_t)(UINT64_C(20)));
        if (!(v14)) break;
        v15 = mk_i_udivrem(v13, UINT64_C(4), 1);
        v16 = mk_i_narrow((uint64_t)(v15), 32);
        v17 = mk_i_narrow((uint64_t)(UINT64_C(3)) - (uint64_t)(v16), 32);
        v18 = mk_i_narrow((uint64_t)(v17) * (uint64_t)(UINT64_C(8)), 32);
        v19 = (v13) % UINT64_C(20);
        v20 = mk_i_udivrem(v13, UINT64_C(4), 0);
        v21 = (v20) % UINT64_C(5);
        v22 = v1.data[v21];
        v23 = mk_i_shr(v22, v18, 32, 0);
        v24 = mk_i_narrow((uint64_t)(v23), 8);
        v12.data[v19] = v24;
        v25 = v13;
        v26 = mk_i_narrow((uint64_t)(v25) + (uint64_t)(UINT64_C(1)), 64);
        v13 = v26;
    }
    return v12;
}
static mk_a20_uint8_t mk_fn9(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    mk_s0 v1;
    (void)&v1;
    mk_s0 v2;
    (void)&v2;
    mk_a20_uint8_t v3;
    (void)&v3;
    v1 = mk_fn6();
    v2 = v1;
    (void)mk_fn7(&(v2), &((*v0)));
    v3 = mk_fn8(&(v2));
    return v3;
}
static uint32_t mk_fn10(uint32_t v0, uint32_t v1) {
    (void)&v0;
    (void)&v1;
    uint32_t v2;
    (void)&v2;
    uint32_t v3;
    (void)&v3;
    uint32_t v4;
    (void)&v4;
    uint32_t v5;
    (void)&v5;
    v2 = mk_i_narrow((uint64_t)(v0) << ((uint64_t)(v1) & 31U), 32);
    v3 = mk_i_narrow((uint64_t)(UINT64_C(32)) - (uint64_t)(v1), 32);
    v4 = mk_i_shr(v0, v3, 32, 0);
    v5 = mk_i_narrow((uint64_t)(v2) | (uint64_t)(v4), 32);
    return v5;
}
static mk_unit mk_fn11(mk_a5_uint32_t *v0, mk_a64_uint8_t *v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a80_uint32_t v2;
    MK_UNUSED_LOCAL uint32_t v9, v10, v14, v15, v16, v20, v21, v22, v26, v27, v33, v36, v37, v40, v41, v44;
    MK_UNUSED_LOCAL uint32_t v45, v47, v51, v53, v55, v57, v59, v62, v63, v64, v65, v66, v68, v69, v70, v72;
    MK_UNUSED_LOCAL uint32_t v73, v74, v75, v76, v77, v78, v79, v80, v81, v82, v83, v85, v86, v87, v92, v93;
    MK_UNUSED_LOCAL uint32_t v96, v97, v100, v101, v104, v105, v108, v109;
    MK_UNUSED_LOCAL uint64_t v3, v5, v6, v7, v11, v12, v17, v18, v23, v24, v28, v29, v31, v32, v34, v35;
    MK_UNUSED_LOCAL uint64_t v38, v39, v42, v43, v46, v48, v49, v84, v88, v89;
    MK_UNUSED_LOCAL uint8_t v4, v8, v13, v19, v25, v30, v60, v61, v67, v71;
    for (size_t i = 0; i < 80; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    v3 = UINT64_C(0);
    for (;;) {
        v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(16)));
        if (!(v4)) break;
        v5 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v3), 64);
        v6 = (v3) % UINT64_C(80);
        v7 = (v5) % UINT64_C(64);
        v8 = (*v1).data[v7];
        v9 = mk_i_narrow((uint64_t)(v8), 32);
        v10 = mk_i_narrow((uint64_t)(v9) << ((uint64_t)(UINT64_C(24)) & 31U), 32);
        v11 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v12 = (v11) % UINT64_C(64);
        v13 = (*v1).data[v12];
        v14 = mk_i_narrow((uint64_t)(v13), 32);
        v15 = mk_i_narrow((uint64_t)(v14) << ((uint64_t)(UINT64_C(16)) & 31U), 32);
        v16 = mk_i_narrow((uint64_t)(v10) | (uint64_t)(v15), 32);
        v17 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(2)), 64);
        v18 = (v17) % UINT64_C(64);
        v19 = (*v1).data[v18];
        v20 = mk_i_narrow((uint64_t)(v19), 32);
        v21 = mk_i_narrow((uint64_t)(v20) << ((uint64_t)(UINT64_C(8)) & 31U), 32);
        v22 = mk_i_narrow((uint64_t)(v16) | (uint64_t)(v21), 32);
        v23 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(3)), 64);
        v24 = (v23) % UINT64_C(64);
        v25 = (*v1).data[v24];
        v26 = mk_i_narrow((uint64_t)(v25), 32);
        v27 = mk_i_narrow((uint64_t)(v22) | (uint64_t)(v26), 32);
        v2.data[v6] = v27;
        v28 = v3;
        v29 = mk_i_narrow((uint64_t)(v28) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v29;
    }
    for (;;) {
        v30 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(80)));
        if (!(v30)) break;
        v31 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(3)), 64);
        v32 = (v31) % UINT64_C(80);
        v33 = v2.data[v32];
        v34 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(8)), 64);
        v35 = (v34) % UINT64_C(80);
        v36 = v2.data[v35];
        v37 = mk_i_narrow((uint64_t)(v33) ^ (uint64_t)(v36), 32);
        v38 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(14)), 64);
        v39 = (v38) % UINT64_C(80);
        v40 = v2.data[v39];
        v41 = mk_i_narrow((uint64_t)(v37) ^ (uint64_t)(v40), 32);
        v42 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(16)), 64);
        v43 = (v42) % UINT64_C(80);
        v44 = v2.data[v43];
        v45 = mk_i_narrow((uint64_t)(v41) ^ (uint64_t)(v44), 32);
        v46 = (v3) % UINT64_C(80);
        v47 = mk_fn10(v45, UINT64_C(1));
        v2.data[v46] = v47;
        v48 = v3;
        v49 = mk_i_narrow((uint64_t)(v48) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v49;
    }
    v51 = (*v0).data[0];
    v53 = (*v0).data[1];
    v55 = (*v0).data[2];
    v57 = (*v0).data[3];
    v59 = (*v0).data[4];
    v3 = UINT64_C(0);
    for (;;) {
        v60 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(80)));
        if (!(v60)) break;
        v61 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(20)));
        if (v61) {
            v63 = mk_i_narrow((uint64_t)(v53) & (uint64_t)(v55), 32);
            v64 = mk_i_narrow(~(uint64_t)(v53), 32);
            v65 = mk_i_narrow((uint64_t)(v64) & (uint64_t)(v57), 32);
            v66 = mk_i_narrow((uint64_t)(v63) | (uint64_t)(v65), 32);
            v62 = (uint32_t)((0U + (uint32_t)(v66)) + (uint32_t)(UINT64_C(1518500249)));
        }
        else {
            v67 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(40)));
            if (v67) {
                v69 = mk_i_narrow((uint64_t)(v53) ^ (uint64_t)(v55), 32);
                v70 = mk_i_narrow((uint64_t)(v69) ^ (uint64_t)(v57), 32);
                v68 = (uint32_t)((0U + (uint32_t)(v70)) + (uint32_t)(UINT64_C(1859775393)));
            }
            else {
                v71 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(60)));
                if (v71) {
                    v73 = mk_i_narrow((uint64_t)(v53) & (uint64_t)(v55), 32);
                    v74 = mk_i_narrow((uint64_t)(v53) & (uint64_t)(v57), 32);
                    v75 = mk_i_narrow((uint64_t)(v53) & (uint64_t)(mk_i_narrow((uint64_t)(v55) | (uint64_t)(v57), 32)), 32);
                    v76 = mk_i_narrow((uint64_t)(v55) & (uint64_t)(v57), 32);
                    v77 = mk_i_narrow((uint64_t)(v75) | (uint64_t)(v76), 32);
                    v72 = (uint32_t)((0U + (uint32_t)(v77)) + (uint32_t)(UINT64_C(2400959708)));
                }
                else {
                    v78 = mk_i_narrow((uint64_t)(v53) ^ (uint64_t)(v55), 32);
                    v79 = mk_i_narrow((uint64_t)(v78) ^ (uint64_t)(v57), 32);
                    v72 = (uint32_t)((0U + (uint32_t)(v79)) + (uint32_t)(UINT64_C(3395469782)));
                }
                v68 = v72;
            }
            v62 = v68;
        }
        v80 = v62;
        v81 = mk_fn10(v51, UINT64_C(5));
        v82 = (uint32_t)((0U + (uint32_t)(v81)) + (uint32_t)(v80));
        v83 = (uint32_t)((0U + (uint32_t)(v82)) + (uint32_t)(v59));
        v84 = (v3) % UINT64_C(80);
        v85 = v2.data[v84];
        v86 = (uint32_t)((0U + (uint32_t)(v83)) + (uint32_t)(v85));
        v59 = v57;
        v57 = v55;
        v87 = mk_fn10(v53, UINT64_C(30));
        v55 = v87;
        v53 = v51;
        v51 = v86;
        v88 = v3;
        v89 = mk_i_narrow((uint64_t)(v88) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v89;
    }
    v92 = (*v0).data[0];
    v93 = (uint32_t)((0U + (uint32_t)(v92)) + (uint32_t)(v51));
    (*v0).data[0] = v93;
    v96 = (*v0).data[1];
    v97 = (uint32_t)((0U + (uint32_t)(v96)) + (uint32_t)(v53));
    (*v0).data[1] = v97;
    v100 = (*v0).data[2];
    v101 = (uint32_t)((0U + (uint32_t)(v100)) + (uint32_t)(v55));
    (*v0).data[2] = v101;
    v104 = (*v0).data[3];
    v105 = (uint32_t)((0U + (uint32_t)(v104)) + (uint32_t)(v57));
    (*v0).data[3] = v105;
    v108 = (*v0).data[4];
    v109 = (uint32_t)((0U + (uint32_t)(v108)) + (uint32_t)(v59));
    (*v0).data[4] = v109;
    return (mk_unit){0};
}
static mk_unit mk_fn12(mk_a64_uint8_t *v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    v2 = v1;
    if (v2 < UINT64_C(64) && mk_bulk_fill8(((*v0).data + v2), NULL, UINT64_C(64) - v2, (const uint64_t[]){UINT64_C(0)})) v2 = UINT64_C(64);
    for (;;) {
        v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(64)));
        if (!(v3)) break;
        v4 = (v2) % UINT64_C(64);
        (*v0).data[v4] = UINT64_C(0);
        v5 = v2;
        v6 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v6;
    }
    return (mk_unit){0};
}
static mk_unit mk_fn13(mk_a64_uint8_t *v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL uint32_t v6, v7;
    MK_UNUSED_LOCAL uint64_t v2, v4, v5, v8, v10, v11;
    MK_UNUSED_LOCAL uint8_t v3, v9;
    v2 = UINT64_C(0);
    MK_UNROLL_LOOP
    for (;;) {
        v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(8)));
        if (!(v3)) break;
        v4 = mk_i_narrow((uint64_t)(UINT64_C(63)) - (uint64_t)(v2), 64);
        v5 = (v4) % UINT64_C(64);
        v6 = mk_i_narrow((uint64_t)(v2), 32);
        v7 = mk_i_narrow((uint64_t)(v6) * (uint64_t)(UINT64_C(8)), 32);
        v8 = mk_i_shr(v1, v7, 64, 0);
        v9 = mk_i_narrow((uint64_t)(v8), 8);
        (*v0).data[v5] = v9;
        v10 = v2;
        v11 = mk_i_narrow((uint64_t)(v10) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v11;
    }
    return (mk_unit){0};
}
static uint64_t mk_fn14(uint64_t v0) {
    (void)&v0;
    uint64_t v1;
    (void)&v1;
    v1 = mk_i_narrow((uint64_t)(v0) * (uint64_t)(UINT64_C(8)), 64);
    return v1;
}
static mk_unit mk_fn15(void) {
    MK_UNUSED_LOCAL mk_a0_uint8_t v0;
    MK_UNUSED_LOCAL mk_a20_uint8_t v3, v4, v5, v6, v7, v8, v9, v10, v11;
    MK_UNUSED_LOCAL mk_a3_uint8_t v1;
    MK_UNUSED_LOCAL mk_a56_uint8_t v2;
    v0 = (mk_a0_uint8_t){0};
    v1 = (mk_a3_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99) } };
    v2 = (mk_a56_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99), UINT64_C(100), UINT64_C(98), UINT64_C(99), UINT64_C(100), UINT64_C(101), UINT64_C(99), UINT64_C(100), UINT64_C(101), UINT64_C(102), UINT64_C(100), UINT64_C(101), UINT64_C(102), UINT64_C(103), UINT64_C(101), UINT64_C(102), UINT64_C(103), UINT64_C(104), UINT64_C(102), UINT64_C(103), UINT64_C(104), UINT64_C(105), UINT64_C(103), UINT64_C(104), UINT64_C(105), UINT64_C(106), UINT64_C(104), UINT64_C(105), UINT64_C(106), UINT64_C(107), UINT64_C(105), UINT64_C(106), UINT64_C(107), UINT64_C(108), UINT64_C(106), UINT64_C(107), UINT64_C(108), UINT64_C(109), UINT64_C(107), UINT64_C(108), UINT64_C(109), UINT64_C(110), UINT64_C(108), UINT64_C(109), UINT64_C(110), UINT64_C(111), UINT64_C(109), UINT64_C(110), UINT64_C(111), UINT64_C(112), UINT64_C(110), UINT64_C(111), UINT64_C(112), UINT64_C(113) } };
    v3 = (mk_a20_uint8_t){ .data = { UINT64_C(218), UINT64_C(57), UINT64_C(163), UINT64_C(238), UINT64_C(94), UINT64_C(107), UINT64_C(75), UINT64_C(13), UINT64_C(50), UINT64_C(85), UINT64_C(191), UINT64_C(239), UINT64_C(149), UINT64_C(96), UINT64_C(24), UINT64_C(144), UINT64_C(175), UINT64_C(216), UINT64_C(7), UINT64_C(9) } };
    v4 = (mk_a20_uint8_t){ .data = { UINT64_C(169), UINT64_C(153), UINT64_C(62), UINT64_C(54), UINT64_C(71), UINT64_C(6), UINT64_C(129), UINT64_C(106), UINT64_C(186), UINT64_C(62), UINT64_C(37), UINT64_C(113), UINT64_C(120), UINT64_C(80), UINT64_C(194), UINT64_C(108), UINT64_C(156), UINT64_C(208), UINT64_C(216), UINT64_C(157) } };
    v5 = (mk_a20_uint8_t){ .data = { UINT64_C(132), UINT64_C(152), UINT64_C(62), UINT64_C(68), UINT64_C(28), UINT64_C(59), UINT64_C(210), UINT64_C(110), UINT64_C(186), UINT64_C(174), UINT64_C(74), UINT64_C(161), UINT64_C(249), UINT64_C(81), UINT64_C(41), UINT64_C(229), UINT64_C(229), UINT64_C(70), UINT64_C(112), UINT64_C(241) } };
    v6 = mk_fn9(&(mk_slice_uint8_t){ .data = &(uint8_t){0}, .len = UINT64_C(0) });
    v7 = v6;
    v8 = mk_fn9(&(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(3) });
    v9 = v8;
    v10 = mk_fn9(&(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(56) });
    v11 = v10;
    return (mk_unit){0};
}
static mk_unit mk_fn16(void) {
    MK_UNUSED_LOCAL mk_a20_uint8_t v2, v5, v6, v7, v8, v9, v10;
    MK_UNUSED_LOCAL mk_a24_uint8_t v0;
    MK_UNUSED_LOCAL mk_a36_uint8_t v1;
    MK_UNUSED_LOCAL mk_s0 v3, v4;
    v0 = (mk_a24_uint8_t){ .data = { UINT64_C(100), UINT64_C(71), UINT64_C(104), UINT64_C(108), UINT64_C(73), UINT64_C(72), UINT64_C(78), UINT64_C(104), UINT64_C(98), UINT64_C(88), UINT64_C(66), UINT64_C(115), UINT64_C(90), UINT64_C(83), UINT64_C(66), UINT64_C(117), UINT64_C(98), UINT64_C(50), UINT64_C(53), UINT64_C(106), UINT64_C(90), UINT64_C(81), UINT64_C(61), UINT64_C(61) } };
    v1 = (mk_a36_uint8_t){ .data = { UINT64_C(50), UINT64_C(53), UINT64_C(56), UINT64_C(69), UINT64_C(65), UINT64_C(70), UINT64_C(65), UINT64_C(53), UINT64_C(45), UINT64_C(69), UINT64_C(57), UINT64_C(49), UINT64_C(52), UINT64_C(45), UINT64_C(52), UINT64_C(55), UINT64_C(68), UINT64_C(65), UINT64_C(45), UINT64_C(57), UINT64_C(53), UINT64_C(67), UINT64_C(65), UINT64_C(45), UINT64_C(67), UINT64_C(53), UINT64_C(65), UINT64_C(66), UINT64_C(48), UINT64_C(68), UINT64_C(67), UINT64_C(56), UINT64_C(53), UINT64_C(66), UINT64_C(49), UINT64_C(49) } };
    v2 = (mk_a20_uint8_t){ .data = { UINT64_C(179), UINT64_C(122), UINT64_C(79), UINT64_C(44), UINT64_C(192), UINT64_C(98), UINT64_C(79), UINT64_C(22), UINT64_C(144), UINT64_C(246), UINT64_C(70), UINT64_C(6), UINT64_C(207), UINT64_C(56), UINT64_C(89), UINT64_C(69), UINT64_C(178), UINT64_C(190), UINT64_C(196), UINT64_C(234) } };
    v3 = mk_fn6();
    v4 = v3;
    (void)mk_fn7(&(v4), &(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(24) });
    v5 = mk_fn8(&(v4));
    v6 = v5;
    v7 = mk_fn9(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(24) });
    v8 = v7;
    (void)mk_fn7(&(v4), &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(36) });
    v9 = mk_fn8(&(v4));
    v10 = v9;
    return (mk_unit){0};
}
static mk_s1 mk_fn17(void) {
    mk_a8_uint32_t v0;
    (void)&v0;
    mk_a64_uint8_t v1;
    (void)&v1;
    mk_s1 v2;
    (void)&v2;
    v0 = (mk_a8_uint32_t){ .data = { UINT64_C(1779033703), UINT64_C(3144134277), UINT64_C(1013904242), UINT64_C(2773480762), UINT64_C(1359893119), UINT64_C(2600822924), UINT64_C(528734635), UINT64_C(1541459225) } };
    v1 = (mk_a64_uint8_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v2 = (mk_s1){ v0, v1, UINT64_C(0) };
    return v2;
}
static mk_unit mk_fn18(mk_a8_uint32_t *v0, mk_a64_uint8_t *v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a64_uint32_t v2;
    MK_UNUSED_LOCAL uint32_t v9, v10, v14, v15, v16, v20, v21, v22, v26, v27, v33, v36, v37, v38, v39, v40;
    MK_UNUSED_LOCAL uint32_t v41, v42, v43, v44, v45, v46, v50, v51, v54, v55, v56, v60, v62, v64, v66, v68;
    MK_UNUSED_LOCAL uint32_t v70, v72, v74, v77, v78, v79, v80, v81, v82, v83, v84, v85, v86, v87, v89, v90;
    MK_UNUSED_LOCAL uint32_t v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v111;
    MK_UNUSED_LOCAL uint32_t v112, v115, v116, v119, v120, v123, v124, v127, v128, v131, v132, v135, v136, v139, v140;
    MK_UNUSED_LOCAL uint64_t v3, v5, v6, v7, v11, v12, v17, v18, v23, v24, v28, v29, v31, v32, v34, v35;
    MK_UNUSED_LOCAL uint64_t v47, v48, v49, v52, v53, v57, v58, v88, v91, v107, v108;
    MK_UNUSED_LOCAL uint8_t v4, v8, v13, v19, v25, v30, v76;
    if (mk_sha256_available) {
        mk_sha256_block(v0->data, v1->data);
        return (mk_unit){0};
    }
    for (size_t i = 0; i < 64; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    v3 = UINT64_C(0);
    for (;;) {
        v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(16)));
        if (!(v4)) break;
        v5 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v3), 64);
        v6 = (v3) % UINT64_C(64);
        v7 = (v5) % UINT64_C(64);
        v8 = (*v1).data[v7];
        v9 = mk_i_narrow((uint64_t)(v8), 32);
        v10 = mk_i_narrow((uint64_t)(v9) << ((uint64_t)(UINT64_C(24)) & 31U), 32);
        v11 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v12 = (v11) % UINT64_C(64);
        v13 = (*v1).data[v12];
        v14 = mk_i_narrow((uint64_t)(v13), 32);
        v15 = mk_i_narrow((uint64_t)(v14) << ((uint64_t)(UINT64_C(16)) & 31U), 32);
        v16 = mk_i_narrow((uint64_t)(v10) | (uint64_t)(v15), 32);
        v17 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(2)), 64);
        v18 = (v17) % UINT64_C(64);
        v19 = (*v1).data[v18];
        v20 = mk_i_narrow((uint64_t)(v19), 32);
        v21 = mk_i_narrow((uint64_t)(v20) << ((uint64_t)(UINT64_C(8)) & 31U), 32);
        v22 = mk_i_narrow((uint64_t)(v16) | (uint64_t)(v21), 32);
        v23 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(3)), 64);
        v24 = (v23) % UINT64_C(64);
        v25 = (*v1).data[v24];
        v26 = mk_i_narrow((uint64_t)(v25), 32);
        v27 = mk_i_narrow((uint64_t)(v22) | (uint64_t)(v26), 32);
        v2.data[v6] = v27;
        v28 = v3;
        v29 = mk_i_narrow((uint64_t)(v28) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v29;
    }
    for (;;) {
        v30 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(64)));
        if (!(v30)) break;
        v31 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(15)), 64);
        v32 = (v31) % UINT64_C(64);
        v33 = v2.data[v32];
        v34 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(2)), 64);
        v35 = (v34) % UINT64_C(64);
        v36 = v2.data[v35];
        v37 = mk_fn23(v33, UINT64_C(7));
        v38 = mk_fn23(v33, UINT64_C(18));
        v39 = mk_i_narrow((uint64_t)(v37) ^ (uint64_t)(v38), 32);
        v40 = mk_i_shr(v33, UINT64_C(3), 32, 0);
        v41 = mk_i_narrow((uint64_t)(v39) ^ (uint64_t)(v40), 32);
        v42 = mk_fn23(v36, UINT64_C(17));
        v43 = mk_fn23(v36, UINT64_C(19));
        v44 = mk_i_narrow((uint64_t)(v42) ^ (uint64_t)(v43), 32);
        v45 = mk_i_shr(v36, UINT64_C(10), 32, 0);
        v46 = mk_i_narrow((uint64_t)(v44) ^ (uint64_t)(v45), 32);
        v47 = (v3) % UINT64_C(64);
        v48 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(16)), 64);
        v49 = (v48) % UINT64_C(64);
        v50 = v2.data[v49];
        v51 = (uint32_t)((0U + (uint32_t)(v50)) + (uint32_t)(v41));
        v52 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(7)), 64);
        v53 = (v52) % UINT64_C(64);
        v54 = v2.data[v53];
        v55 = (uint32_t)((0U + (uint32_t)(v51)) + (uint32_t)(v54));
        v56 = (uint32_t)((0U + (uint32_t)(v55)) + (uint32_t)(v46));
        v2.data[v47] = v56;
        v57 = v3;
        v58 = mk_i_narrow((uint64_t)(v57) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v58;
    }
    v60 = (*v0).data[0];
    v62 = (*v0).data[1];
    v64 = (*v0).data[2];
    v66 = (*v0).data[3];
    v68 = (*v0).data[4];
    v70 = (*v0).data[5];
    v72 = (*v0).data[6];
    v74 = (*v0).data[7];
    v3 = UINT64_C(0);
    for (;;) {
        v76 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(64)));
        if (!(v76)) break;
        v77 = mk_fn23(v68, UINT64_C(6));
        v78 = mk_fn23(v68, UINT64_C(11));
        v79 = mk_i_narrow((uint64_t)(v77) ^ (uint64_t)(v78), 32);
        v80 = mk_fn23(v68, UINT64_C(25));
        v81 = mk_i_narrow((uint64_t)(v79) ^ (uint64_t)(v80), 32);
        v82 = mk_i_narrow((uint64_t)(v68) & (uint64_t)(v70), 32);
        v83 = mk_i_narrow(~(uint64_t)(v68), 32);
        v84 = mk_i_narrow((uint64_t)(v83) & (uint64_t)(v72), 32);
        v85 = mk_i_narrow((uint64_t)(v82) ^ (uint64_t)(v84), 32);
        v86 = (uint32_t)((0U + (uint32_t)(v74)) + (uint32_t)(v81));
        v87 = (uint32_t)((0U + (uint32_t)(v86)) + (uint32_t)(v85));
        v88 = (v3) % UINT64_C(64);
        v89 = mk_table0.data[v88];
        v90 = (uint32_t)((0U + (uint32_t)(v87)) + (uint32_t)(v89));
        v91 = (v3) % UINT64_C(64);
        v92 = v2.data[v91];
        v93 = (uint32_t)((0U + (uint32_t)(v90)) + (uint32_t)(v92));
        v94 = mk_fn23(v60, UINT64_C(2));
        v95 = mk_fn23(v60, UINT64_C(13));
        v96 = mk_i_narrow((uint64_t)(v94) ^ (uint64_t)(v95), 32);
        v97 = mk_fn23(v60, UINT64_C(22));
        v98 = mk_i_narrow((uint64_t)(v96) ^ (uint64_t)(v97), 32);
        v99 = mk_i_narrow((uint64_t)(v60) & (uint64_t)(v62), 32);
        v100 = mk_i_narrow((uint64_t)(v60) & (uint64_t)(v64), 32);
        v101 = mk_i_narrow((uint64_t)(v60) & (uint64_t)(mk_i_narrow((uint64_t)(v62) ^ (uint64_t)(v64), 32)), 32);
        v102 = mk_i_narrow((uint64_t)(v62) & (uint64_t)(v64), 32);
        v103 = mk_i_narrow((uint64_t)(v101) ^ (uint64_t)(v102), 32);
        v104 = (uint32_t)((0U + (uint32_t)(v98)) + (uint32_t)(v103));
        v74 = v72;
        v72 = v70;
        v70 = v68;
        v105 = (uint32_t)((0U + (uint32_t)(v66)) + (uint32_t)(v93));
        v68 = v105;
        v66 = v64;
        v64 = v62;
        v62 = v60;
        v106 = (uint32_t)((0U + (uint32_t)(v93)) + (uint32_t)(v104));
        v60 = v106;
        v107 = v3;
        v108 = mk_i_narrow((uint64_t)(v107) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v108;
    }
    v111 = (*v0).data[0];
    v112 = (uint32_t)((0U + (uint32_t)(v111)) + (uint32_t)(v60));
    (*v0).data[0] = v112;
    v115 = (*v0).data[1];
    v116 = (uint32_t)((0U + (uint32_t)(v115)) + (uint32_t)(v62));
    (*v0).data[1] = v116;
    v119 = (*v0).data[2];
    v120 = (uint32_t)((0U + (uint32_t)(v119)) + (uint32_t)(v64));
    (*v0).data[2] = v120;
    v123 = (*v0).data[3];
    v124 = (uint32_t)((0U + (uint32_t)(v123)) + (uint32_t)(v66));
    (*v0).data[3] = v124;
    v127 = (*v0).data[4];
    v128 = (uint32_t)((0U + (uint32_t)(v127)) + (uint32_t)(v68));
    (*v0).data[4] = v128;
    v131 = (*v0).data[5];
    v132 = (uint32_t)((0U + (uint32_t)(v131)) + (uint32_t)(v70));
    (*v0).data[5] = v132;
    v135 = (*v0).data[6];
    v136 = (uint32_t)((0U + (uint32_t)(v135)) + (uint32_t)(v72));
    (*v0).data[6] = v136;
    v139 = (*v0).data[7];
    v140 = (uint32_t)((0U + (uint32_t)(v139)) + (uint32_t)(v74));
    (*v0).data[7] = v140;
    return (mk_unit){0};
}
static mk_unit mk_fn19(mk_s1 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a64_uint8_t v3;
    MK_UNUSED_LOCAL mk_a8_uint32_t v2;
    MK_UNUSED_LOCAL uint64_t v4, v5, v6, v7, v8, v10, v11, v13, v14, v16, v17, v18, v19, v20, v21;
    MK_UNUSED_LOCAL uint8_t v9, v12, v15;
    v2 = (*v0).f0;
    v3 = (*v0).f1;
    v4 = (*v0).f2;
    v5 = mk_i_udivrem(v4, UINT64_C(64), 1);
    v6 = mk_i_narrow((uint64_t)(v5), 64);
    v7 = UINT64_C(0);
    for (;;) {
        v8 = (*v1).len;
        v9 = ((uint64_t)(v7) < (uint64_t)(v8));
        if (!(v9)) break;
        v10 = (v6) % UINT64_C(64);
        v11 = v7;
        v12 = (*v1).data[v11];
        v3.data[v10] = v12;
        v13 = v6;
        v14 = mk_i_narrow((uint64_t)(v13) + (uint64_t)(UINT64_C(1)), 64);
        v6 = v14;
        v15 = ((v6) == (UINT64_C(64)));
        if (v15) {
            (void)mk_fn18(&(v2), &(v3));
            v6 = UINT64_C(0);
        }
        v16 = v7;
        v17 = mk_i_narrow((uint64_t)(v16) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v17;
    }
    (*v0).f0 = v2;
    (*v0).f1 = v3;
    v18 = (*v0).f2;
    v19 = (*v1).len;
    v20 = mk_i_narrow((uint64_t)(v19), 64);
    v21 = mk_i_narrow((uint64_t)(v18) + (uint64_t)(v20), 64);
    (*v0).f2 = v21;
    return (mk_unit){0};
}
static mk_a32_uint8_t mk_fn20(mk_s1 *v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a32_uint8_t v12;
    MK_UNUSED_LOCAL mk_a64_uint8_t v2, v9;
    MK_UNUSED_LOCAL mk_a8_uint32_t v1;
    MK_UNUSED_LOCAL uint32_t v16, v17, v18, v22, v23;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v6, v7, v10, v11, v13, v15, v19, v20, v21, v25, v26;
    MK_UNUSED_LOCAL uint8_t v8, v14, v24;
    v1 = (*v0).f0;
    v2 = (*v0).f1;
    v3 = (*v0).f2;
    v4 = mk_i_udivrem(v3, UINT64_C(64), 1);
    v5 = mk_i_narrow((uint64_t)(v4), 64);
    v6 = (v5) % UINT64_C(64);
    v2.data[v6] = UINT64_C(128);
    v7 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
    (void)mk_fn24(&(v2), v7);
    v8 = ((uint64_t)(v5) >= (uint64_t)(UINT64_C(56)));
    if (v8) {
        (void)mk_fn18(&(v1), &(v2));
        for (size_t i = 0; i < 64; ++i) {
            v9.data[i] = UINT64_C(0);
        }
        v2 = v9;
    }
    v10 = (*v0).f2;
    v11 = mk_i_narrow((uint64_t)(v10) * (uint64_t)(UINT64_C(8)), 64);
    (void)mk_fn25(&(v2), v11);
    (void)mk_fn18(&(v1), &(v2));
    for (size_t i = 0; i < 32; ++i) {
        v12.data[i] = UINT64_C(0);
    }
    v13 = UINT64_C(0);
    for (;;) {
        v14 = ((uint64_t)(v13) < (uint64_t)(UINT64_C(32)));
        if (!(v14)) break;
        v15 = mk_i_udivrem(v13, UINT64_C(4), 1);
        v16 = mk_i_narrow((uint64_t)(v15), 32);
        v17 = mk_i_narrow((uint64_t)(UINT64_C(3)) - (uint64_t)(v16), 32);
        v18 = mk_i_narrow((uint64_t)(v17) * (uint64_t)(UINT64_C(8)), 32);
        v19 = (v13) % UINT64_C(32);
        v20 = mk_i_udivrem(v13, UINT64_C(4), 0);
        v21 = (v20) % UINT64_C(8);
        v22 = v1.data[v21];
        v23 = mk_i_shr(v22, v18, 32, 0);
        v24 = mk_i_narrow((uint64_t)(v23), 8);
        v12.data[v19] = v24;
        v25 = v13;
        v26 = mk_i_narrow((uint64_t)(v25) + (uint64_t)(UINT64_C(1)), 64);
        v13 = v26;
    }
    return v12;
}
static mk_a32_uint8_t mk_fn21(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    mk_s1 v1;
    (void)&v1;
    mk_s1 v2;
    (void)&v2;
    mk_a32_uint8_t v3;
    (void)&v3;
    v1 = mk_fn17();
    v2 = v1;
    (void)mk_fn19(&(v2), &((*v0)));
    v3 = mk_fn20(&(v2));
    return v3;
}
static mk_a28_uint8_t mk_fn22(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    MK_UNUSED_LOCAL mk_a28_uint8_t v6;
    MK_UNUSED_LOCAL mk_a32_uint8_t v4, v5;
    MK_UNUSED_LOCAL mk_a8_uint32_t v3;
    MK_UNUSED_LOCAL mk_s1 v1, v2;
    MK_UNUSED_LOCAL uint64_t v7, v9, v10, v12, v13;
    MK_UNUSED_LOCAL uint8_t v8, v11;
    v1 = mk_fn17();
    v2 = v1;
    v3 = (mk_a8_uint32_t){ .data = { UINT64_C(3238371032), UINT64_C(914150663), UINT64_C(812702999), UINT64_C(4144912697), UINT64_C(4290775857), UINT64_C(1750603025), UINT64_C(1694076839), UINT64_C(3204075428) } };
    v2.f0 = v3;
    (void)mk_fn19(&(v2), &((*v0)));
    v4 = mk_fn20(&(v2));
    v5 = v4;
    for (size_t i = 0; i < 28; ++i) {
        v6.data[i] = UINT64_C(0);
    }
    v7 = UINT64_C(0);
    if (v7 < UINT64_C(28) && UINT64_C(28) <= UINT64_C(32) && mk_bulk_copy8((v6.data + v7), (v5.data + v7), UINT64_C(28) - v7, NULL)) v7 = UINT64_C(28);
    for (;;) {
        v8 = ((uint64_t)(v7) < (uint64_t)(UINT64_C(28)));
        if (!(v8)) break;
        v9 = (v7) % UINT64_C(28);
        v10 = (v7) % UINT64_C(32);
        v11 = v5.data[v10];
        v6.data[v9] = v11;
        v12 = v7;
        v13 = mk_i_narrow((uint64_t)(v12) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v13;
    }
    return v6;
}
static uint32_t mk_fn23(uint32_t v0, uint32_t v1) {
    (void)&v0;
    (void)&v1;
    uint32_t v2;
    (void)&v2;
    uint32_t v3;
    (void)&v3;
    uint32_t v4;
    (void)&v4;
    uint32_t v5;
    (void)&v5;
    v2 = mk_i_shr(v0, v1, 32, 0);
    v3 = mk_i_narrow((uint64_t)(UINT64_C(32)) - (uint64_t)(v1), 32);
    v4 = mk_i_narrow((uint64_t)(v0) << ((uint64_t)(v3) & 31U), 32);
    v5 = mk_i_narrow((uint64_t)(v2) | (uint64_t)(v4), 32);
    return v5;
}
static mk_unit mk_fn24(mk_a64_uint8_t *v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    v2 = v1;
    if (v2 < UINT64_C(64) && mk_bulk_fill8(((*v0).data + v2), NULL, UINT64_C(64) - v2, (const uint64_t[]){UINT64_C(0)})) v2 = UINT64_C(64);
    for (;;) {
        v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(64)));
        if (!(v3)) break;
        v4 = (v2) % UINT64_C(64);
        (*v0).data[v4] = UINT64_C(0);
        v5 = v2;
        v6 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v6;
    }
    return (mk_unit){0};
}
static mk_unit mk_fn25(mk_a64_uint8_t *v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL uint32_t v6, v7;
    MK_UNUSED_LOCAL uint64_t v2, v4, v5, v8, v10, v11;
    MK_UNUSED_LOCAL uint8_t v3, v9;
    v2 = UINT64_C(0);
    MK_UNROLL_LOOP
    for (;;) {
        v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(8)));
        if (!(v3)) break;
        v4 = mk_i_narrow((uint64_t)(UINT64_C(63)) - (uint64_t)(v2), 64);
        v5 = (v4) % UINT64_C(64);
        v6 = mk_i_narrow((uint64_t)(v2), 32);
        v7 = mk_i_narrow((uint64_t)(v6) * (uint64_t)(UINT64_C(8)), 32);
        v8 = mk_i_shr(v1, v7, 64, 0);
        v9 = mk_i_narrow((uint64_t)(v8), 8);
        (*v0).data[v5] = v9;
        v10 = v2;
        v11 = mk_i_narrow((uint64_t)(v10) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v11;
    }
    return (mk_unit){0};
}
static mk_unit mk_fn26(void) {
    MK_UNUSED_LOCAL mk_a0_uint8_t v0;
    MK_UNUSED_LOCAL mk_a128_uint8_t v28;
    MK_UNUSED_LOCAL mk_a32_uint8_t v1, v2, v3, v5, v6, v7, v9, v10, v11, v13, v14, v15, v17, v18, v19, v21;
    MK_UNUSED_LOCAL mk_a32_uint8_t v22, v23, v25, v26, v27, v29, v30, v31;
    MK_UNUSED_LOCAL mk_a3_uint8_t v4;
    MK_UNUSED_LOCAL mk_a55_uint8_t v8;
    MK_UNUSED_LOCAL mk_a56_uint8_t v12;
    MK_UNUSED_LOCAL mk_a63_uint8_t v16;
    MK_UNUSED_LOCAL mk_a64_uint8_t v20;
    MK_UNUSED_LOCAL mk_a65_uint8_t v24;
    v0 = (mk_a0_uint8_t){0};
    v1 = mk_fn21(&(mk_slice_uint8_t){ .data = &(uint8_t){0}, .len = UINT64_C(0) });
    v2 = v1;
    v3 = (mk_a32_uint8_t){ .data = { UINT64_C(227), UINT64_C(176), UINT64_C(196), UINT64_C(66), UINT64_C(152), UINT64_C(252), UINT64_C(28), UINT64_C(20), UINT64_C(154), UINT64_C(251), UINT64_C(244), UINT64_C(200), UINT64_C(153), UINT64_C(111), UINT64_C(185), UINT64_C(36), UINT64_C(39), UINT64_C(174), UINT64_C(65), UINT64_C(228), UINT64_C(100), UINT64_C(155), UINT64_C(147), UINT64_C(76), UINT64_C(164), UINT64_C(149), UINT64_C(153), UINT64_C(27), UINT64_C(120), UINT64_C(82), UINT64_C(184), UINT64_C(85) } };
    v4 = (mk_a3_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99) } };
    v5 = mk_fn21(&(mk_slice_uint8_t){ .data = v4.data, .len = UINT64_C(3) });
    v6 = v5;
    v7 = (mk_a32_uint8_t){ .data = { UINT64_C(186), UINT64_C(120), UINT64_C(22), UINT64_C(191), UINT64_C(143), UINT64_C(1), UINT64_C(207), UINT64_C(234), UINT64_C(65), UINT64_C(65), UINT64_C(64), UINT64_C(222), UINT64_C(93), UINT64_C(174), UINT64_C(34), UINT64_C(35), UINT64_C(176), UINT64_C(3), UINT64_C(97), UINT64_C(163), UINT64_C(150), UINT64_C(23), UINT64_C(122), UINT64_C(156), UINT64_C(180), UINT64_C(16), UINT64_C(255), UINT64_C(97), UINT64_C(242), UINT64_C(0), UINT64_C(21), UINT64_C(173) } };
    for (size_t i = 0; i < 55; ++i) {
        v8.data[i] = UINT64_C(97);
    }
    v9 = mk_fn21(&(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(55) });
    v10 = v9;
    v11 = (mk_a32_uint8_t){ .data = { UINT64_C(159), UINT64_C(67), UINT64_C(144), UINT64_C(248), UINT64_C(211), UINT64_C(12), UINT64_C(45), UINT64_C(217), UINT64_C(46), UINT64_C(201), UINT64_C(240), UINT64_C(149), UINT64_C(182), UINT64_C(94), UINT64_C(43), UINT64_C(154), UINT64_C(233), UINT64_C(176), UINT64_C(169), UINT64_C(37), UINT64_C(165), UINT64_C(37), UINT64_C(142), UINT64_C(36), UINT64_C(28), UINT64_C(159), UINT64_C(30), UINT64_C(145), UINT64_C(15), UINT64_C(115), UINT64_C(67), UINT64_C(24) } };
    for (size_t i = 0; i < 56; ++i) {
        v12.data[i] = UINT64_C(97);
    }
    v13 = mk_fn21(&(mk_slice_uint8_t){ .data = v12.data, .len = UINT64_C(56) });
    v14 = v13;
    v15 = (mk_a32_uint8_t){ .data = { UINT64_C(179), UINT64_C(84), UINT64_C(57), UINT64_C(164), UINT64_C(172), UINT64_C(111), UINT64_C(9), UINT64_C(72), UINT64_C(182), UINT64_C(214), UINT64_C(249), UINT64_C(227), UINT64_C(198), UINT64_C(175), UINT64_C(15), UINT64_C(95), UINT64_C(89), UINT64_C(12), UINT64_C(226), UINT64_C(15), UINT64_C(27), UINT64_C(222), UINT64_C(112), UINT64_C(144), UINT64_C(239), UINT64_C(121), UINT64_C(112), UINT64_C(104), UINT64_C(110), UINT64_C(198), UINT64_C(115), UINT64_C(138) } };
    for (size_t i = 0; i < 63; ++i) {
        v16.data[i] = UINT64_C(97);
    }
    v17 = mk_fn21(&(mk_slice_uint8_t){ .data = v16.data, .len = UINT64_C(63) });
    v18 = v17;
    v19 = (mk_a32_uint8_t){ .data = { UINT64_C(125), UINT64_C(62), UINT64_C(116), UINT64_C(160), UINT64_C(93), UINT64_C(125), UINT64_C(177), UINT64_C(91), UINT64_C(206), UINT64_C(74), UINT64_C(217), UINT64_C(236), UINT64_C(6), UINT64_C(88), UINT64_C(234), UINT64_C(152), UINT64_C(227), UINT64_C(240), UINT64_C(110), UINT64_C(238), UINT64_C(207), UINT64_C(22), UINT64_C(180), UINT64_C(198), UINT64_C(255), UINT64_C(242), UINT64_C(218), UINT64_C(69), UINT64_C(125), UINT64_C(220), UINT64_C(47), UINT64_C(52) } };
    for (size_t i = 0; i < 64; ++i) {
        v20.data[i] = UINT64_C(97);
    }
    v21 = mk_fn21(&(mk_slice_uint8_t){ .data = v20.data, .len = UINT64_C(64) });
    v22 = v21;
    v23 = (mk_a32_uint8_t){ .data = { UINT64_C(255), UINT64_C(224), UINT64_C(84), UINT64_C(254), UINT64_C(122), UINT64_C(224), UINT64_C(203), UINT64_C(109), UINT64_C(198), UINT64_C(92), UINT64_C(58), UINT64_C(249), UINT64_C(182), UINT64_C(29), UINT64_C(82), UINT64_C(9), UINT64_C(244), UINT64_C(57), UINT64_C(133), UINT64_C(29), UINT64_C(180), UINT64_C(61), UINT64_C(11), UINT64_C(165), UINT64_C(153), UINT64_C(115), UINT64_C(55), UINT64_C(223), UINT64_C(21), UINT64_C(70), UINT64_C(104), UINT64_C(235) } };
    for (size_t i = 0; i < 65; ++i) {
        v24.data[i] = UINT64_C(97);
    }
    v25 = mk_fn21(&(mk_slice_uint8_t){ .data = v24.data, .len = UINT64_C(65) });
    v26 = v25;
    v27 = (mk_a32_uint8_t){ .data = { UINT64_C(99), UINT64_C(83), UINT64_C(97), UINT64_C(196), UINT64_C(139), UINT64_C(185), UINT64_C(234), UINT64_C(177), UINT64_C(65), UINT64_C(152), UINT64_C(231), UINT64_C(110), UINT64_C(168), UINT64_C(171), UINT64_C(127), UINT64_C(26), UINT64_C(65), UINT64_C(104), UINT64_C(93), UINT64_C(106), UINT64_C(214), UINT64_C(42), UINT64_C(169), UINT64_C(20), UINT64_C(109), UINT64_C(48), UINT64_C(29), UINT64_C(79), UINT64_C(23), UINT64_C(235), UINT64_C(10), UINT64_C(224) } };
    for (size_t i = 0; i < 128; ++i) {
        v28.data[i] = UINT64_C(97);
    }
    v29 = mk_fn21(&(mk_slice_uint8_t){ .data = v28.data, .len = UINT64_C(128) });
    v30 = v29;
    v31 = (mk_a32_uint8_t){ .data = { UINT64_C(104), UINT64_C(54), UINT64_C(207), UINT64_C(19), UINT64_C(186), UINT64_C(196), UINT64_C(0), UINT64_C(233), UINT64_C(16), UINT64_C(80), UINT64_C(113), UINT64_C(205), UINT64_C(106), UINT64_C(244), UINT64_C(112), UINT64_C(132), UINT64_C(223), UINT64_C(172), UINT64_C(173), UINT64_C(78), UINT64_C(94), UINT64_C(48), UINT64_C(44), UINT64_C(148), UINT64_C(191), UINT64_C(237), UINT64_C(36), UINT64_C(224), UINT64_C(19), UINT64_C(175), UINT64_C(183), UINT64_C(62) } };
    return (mk_unit){0};
}
static mk_unit mk_fn27(void) {
    MK_UNUSED_LOCAL mk_a0_uint8_t v4;
    MK_UNUSED_LOCAL mk_a2_uint8_t v3;
    MK_UNUSED_LOCAL mk_a32_uint8_t v5, v6, v7, v8, v9, v10;
    MK_UNUSED_LOCAL mk_a63_uint8_t v2;
    MK_UNUSED_LOCAL mk_s1 v0, v1;
    v0 = mk_fn17();
    v1 = v0;
    for (size_t i = 0; i < 63; ++i) {
        v2.data[i] = UINT64_C(97);
    }
    v3 = (mk_a2_uint8_t){ .data = { UINT64_C(98), UINT64_C(99) } };
    v4 = (mk_a0_uint8_t){0};
    (void)mk_fn19(&(v1), &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(63) });
    v5 = mk_fn20(&(v1));
    v6 = v5;
    v7 = (mk_a32_uint8_t){ .data = { UINT64_C(125), UINT64_C(62), UINT64_C(116), UINT64_C(160), UINT64_C(93), UINT64_C(125), UINT64_C(177), UINT64_C(91), UINT64_C(206), UINT64_C(74), UINT64_C(217), UINT64_C(236), UINT64_C(6), UINT64_C(88), UINT64_C(234), UINT64_C(152), UINT64_C(227), UINT64_C(240), UINT64_C(110), UINT64_C(238), UINT64_C(207), UINT64_C(22), UINT64_C(180), UINT64_C(198), UINT64_C(255), UINT64_C(242), UINT64_C(218), UINT64_C(69), UINT64_C(125), UINT64_C(220), UINT64_C(47), UINT64_C(52) } };
    (void)mk_fn19(&(v1), &(mk_slice_uint8_t){ .data = &(uint8_t){0}, .len = UINT64_C(0) });
    (void)mk_fn19(&(v1), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(2) });
    v8 = mk_fn20(&(v1));
    v9 = v8;
    v10 = (mk_a32_uint8_t){ .data = { UINT64_C(232), UINT64_C(176), UINT64_C(73), UINT64_C(219), UINT64_C(251), UINT64_C(159), UINT64_C(97), UINT64_C(120), UINT64_C(46), UINT64_C(51), UINT64_C(91), UINT64_C(27), UINT64_C(237), UINT64_C(41), UINT64_C(183), UINT64_C(99), UINT64_C(28), UINT64_C(107), UINT64_C(225), UINT64_C(155), UINT64_C(27), UINT64_C(35), UINT64_C(180), UINT64_C(14), UINT64_C(88), UINT64_C(207), UINT64_C(194), UINT64_C(67), UINT64_C(72), UINT64_C(57), UINT64_C(22), UINT64_C(21) } };
    return (mk_unit){0};
}
static mk_unit mk_fn28(void) {
    mk_a3_uint8_t v0;
    (void)&v0;
    mk_a28_uint8_t v1;
    (void)&v1;
    mk_a28_uint8_t v2;
    (void)&v2;
    mk_a28_uint8_t v3;
    (void)&v3;
    v0 = (mk_a3_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99) } };
    v1 = mk_fn22(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(3) });
    v2 = v1;
    v3 = (mk_a28_uint8_t){ .data = { UINT64_C(35), UINT64_C(9), UINT64_C(125), UINT64_C(34), UINT64_C(52), UINT64_C(5), UINT64_C(216), UINT64_C(34), UINT64_C(134), UINT64_C(66), UINT64_C(164), UINT64_C(119), UINT64_C(189), UINT64_C(162), UINT64_C(85), UINT64_C(179), UINT64_C(42), UINT64_C(173), UINT64_C(188), UINT64_C(228), UINT64_C(189), UINT64_C(160), UINT64_C(179), UINT64_C(247), UINT64_C(227), UINT64_C(108), UINT64_C(157), UINT64_C(167) } };
    return (mk_unit){0};
}
static mk_s3 mk_fn29(mk_e2 v0) {
    (void)&v0;
    mk_a8_uint64_t v1;
    (void)&v1;
    mk_a8_uint64_t v2;
    (void)&v2;
    mk_a128_uint8_t v3;
    (void)&v3;
    mk_s3 v4;
    (void)&v4;
    if ((v0).tag == UINT32_C(0)) {
        v1 = (mk_a8_uint64_t){ .data = { UINT64_C(14680500436340154072), UINT64_C(7105036623409894663), UINT64_C(10473403895298186519), UINT64_C(1526699215303891257), UINT64_C(7436329637833083697), UINT64_C(10282925794625328401), UINT64_C(15784041429090275239), UINT64_C(5167115440072839076) } };
    }
    else if ((v0).tag == UINT32_C(1)) {
        v1 = (mk_a8_uint64_t){ .data = { UINT64_C(7640891576956012808), UINT64_C(13503953896175478587), UINT64_C(4354685564936845355), UINT64_C(11912009170470909681), UINT64_C(5840696475078001361), UINT64_C(11170449401992604703), UINT64_C(2270897969802886507), UINT64_C(6620516959819538809) } };
    }
    else if ((v0).tag == UINT32_C(2)) {
        v1 = (mk_a8_uint64_t){ .data = { UINT64_C(10105294471447203234), UINT64_C(8350123849800275158), UINT64_C(2160240930085379202), UINT64_C(7466358040605728719), UINT64_C(1111592415079452072), UINT64_C(8638871050018654530), UINT64_C(4583966954114332360), UINT64_C(1230299281376055969) } };
    }
    else {
        v1 = (mk_a8_uint64_t){ .data = { UINT64_C(2463787394917988140), UINT64_C(11481187982095705282), UINT64_C(2563595384472711505), UINT64_C(10824532655140301501), UINT64_C(10819967247969091555), UINT64_C(13717434660681038226), UINT64_C(3098927326965381290), UINT64_C(1060366662362279074) } };
    }
    v2 = v1;
    for (size_t i = 0; i < 128; ++i) {
        v3.data[i] = UINT64_C(0);
    }
    v4 = (mk_s3){ v0, v2, v3, UINT64_C(0), UINT64_C(0) };
    return v4;
}
static uint8_t mk_fn30(mk_s3 *v0, mk_slice_uint8_t *v1, uint64_t v2) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a128_uint8_t v6;
    MK_UNUSED_LOCAL mk_a8_uint64_t v5;
    MK_UNUSED_LOCAL uint64_t v3, v7, v8, v9, v10, v12, v13, v15, v16, v18, v19, v20, v21, v22, v23, v25;
    MK_UNUSED_LOCAL uint64_t v26;
    MK_UNUSED_LOCAL uint8_t v4, v11, v14, v17, v24;
    v3 = (*v1).len;
    v4 = ((uint64_t)(v2) > (uint64_t)(v3));
    if (v4) {
        return 0;
    }
    v5 = (*v0).f1;
    v6 = (*v0).f2;
    v7 = (*v0).f3;
    v8 = mk_i_udivrem(v7, UINT64_C(128), 1);
    v9 = mk_i_narrow((uint64_t)(v8), 64);
    v10 = UINT64_C(0);
    if (v2 <= v1->len) {
        for (;;) {
            v11 = ((uint64_t)(v10) < (uint64_t)(v2));
            if (!(v11)) break;
            v12 = (v9) % UINT64_C(128);
            v13 = v10;
            v14 = (*v1).data[v13];
            v6.data[v12] = v14;
            v15 = v9;
            v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
            v9 = v16;
            v17 = ((v9) == (UINT64_C(128)));
            if (v17) {
                (void)mk_fn36(&(v5), &(v6));
                v9 = UINT64_C(0);
            }
            v18 = v10;
            v19 = mk_i_narrow((uint64_t)(v18) + (uint64_t)(UINT64_C(1)), 64);
            v10 = v19;
        }
    }
    else {
        for (;;) {
            v11 = ((uint64_t)(v10) < (uint64_t)(v2));
            if (!(v11)) break;
            v12 = (v9) % UINT64_C(128);
            v13 = ((v10) < (*v1).len ? (v10) : (v10) % ((*v1).len + ((*v1).len == 0)));
            v14 = (*v1).data[v13];
            v6.data[v12] = v14;
            v15 = v9;
            v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
            v9 = v16;
            v17 = ((v9) == (UINT64_C(128)));
            if (v17) {
                (void)mk_fn36(&(v5), &(v6));
                v9 = UINT64_C(0);
            }
            v18 = v10;
            v19 = mk_i_narrow((uint64_t)(v18) + (uint64_t)(UINT64_C(1)), 64);
            v10 = v19;
        }
    }
    (*v0).f1 = v5;
    (*v0).f2 = v6;
    v20 = (*v0).f3;
    v21 = mk_i_narrow((uint64_t)(v2), 64);
    v22 = mk_i_narrow((uint64_t)(v20) + (uint64_t)(v21), 64);
    v23 = (*v0).f3;
    v24 = ((uint64_t)(v22) < (uint64_t)(v23));
    if (v24) {
        v25 = (*v0).f4;
        v26 = mk_i_narrow((uint64_t)(v25) + (uint64_t)(UINT64_C(1)), 64);
        (*v0).f4 = v26;
    }
    (*v0).f3 = v22;
    return 1;
}
static mk_unit mk_fn31(mk_s3 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint8_t v4;
    (void)&v4;
    v2 = (*v1).len;
    v4 = mk_fn30(&((*v0)), &((*v1)), v2);
    return (mk_unit){0};
}
static uint8_t mk_fn32(mk_s3 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a128_uint8_t v8, v15;
    MK_UNUSED_LOCAL mk_a8_uint64_t v7;
    MK_UNUSED_LOCAL mk_e2 v2;
    MK_UNUSED_LOCAL uint32_t v30, v31, v32;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v9, v10, v11, v12, v13, v16, v17, v18, v19, v20, v21, v22, v23;
    MK_UNUSED_LOCAL uint64_t v25, v26, v27, v28, v29, v33, v35, v36;
    MK_UNUSED_LOCAL uint8_t v6, v14, v24, v34;
    v2 = (*v0).f0;
    if ((v2).tag == UINT32_C(0)) {
        v3 = UINT64_C(48);
    }
    else if ((v2).tag == UINT32_C(1)) {
        v3 = UINT64_C(64);
    }
    else if ((v2).tag == UINT32_C(2)) {
        v3 = UINT64_C(28);
    }
    else {
        v3 = UINT64_C(32);
    }
    v4 = v3;
    v5 = (*v1).len;
    v6 = !(((v5) == (v4)));
    if (v6) {
        return 0;
    }
    v7 = (*v0).f1;
    v8 = (*v0).f2;
    v9 = (*v0).f3;
    v10 = mk_i_udivrem(v9, UINT64_C(128), 1);
    v11 = mk_i_narrow((uint64_t)(v10), 64);
    v12 = (v11) % UINT64_C(128);
    v8.data[v12] = UINT64_C(128);
    v13 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 64);
    (void)mk_fn37(&(v8), v13);
    v14 = ((uint64_t)(v11) >= (uint64_t)(UINT64_C(112)));
    if (v14) {
        (void)mk_fn36(&(v7), &(v8));
        for (size_t i = 0; i < 128; ++i) {
            v15.data[i] = UINT64_C(0);
        }
        v8 = v15;
    }
    v16 = (*v0).f4;
    v17 = mk_i_narrow((uint64_t)(v16) << ((uint64_t)(UINT64_C(3)) & 63U), 64);
    v18 = (*v0).f3;
    v19 = mk_i_shr(v18, UINT64_C(61), 64, 0);
    v20 = mk_i_narrow((uint64_t)(v17) | (uint64_t)(v19), 64);
    v21 = (*v0).f3;
    v22 = mk_i_narrow((uint64_t)(v21) << ((uint64_t)(UINT64_C(3)) & 63U), 64);
    (void)mk_fn38(&(v8), v20, v22);
    (void)mk_fn36(&(v7), &(v8));
    v23 = UINT64_C(0);
    if (v4 <= v1->len) {
        for (;;) {
            v24 = ((uint64_t)(v23) < (uint64_t)(v4));
            if (!(v24)) break;
            v25 = v23;
            v26 = mk_i_udivrem(v23, UINT64_C(8), 0);
            v27 = (v26) % UINT64_C(8);
            v28 = v7.data[v27];
            v29 = mk_i_udivrem(v23, UINT64_C(8), 1);
            v30 = mk_i_narrow((uint64_t)(v29), 32);
            v31 = mk_i_narrow((uint64_t)(UINT64_C(7)) - (uint64_t)(v30), 32);
            v32 = mk_i_narrow((uint64_t)(v31) * (uint64_t)(UINT64_C(8)), 32);
            v33 = mk_i_shr(v28, v32, 64, 0);
            v34 = mk_i_narrow((uint64_t)(v33), 8);
            (*v1).data[v25] = v34;
            v35 = v23;
            v36 = mk_i_narrow((uint64_t)(v35) + (uint64_t)(UINT64_C(1)), 64);
            v23 = v36;
        }
    }
    else {
        for (;;) {
            v24 = ((uint64_t)(v23) < (uint64_t)(v4));
            if (!(v24)) break;
            v25 = ((v23) < (*v1).len ? (v23) : (v23) % ((*v1).len + ((*v1).len == 0)));
            v26 = mk_i_udivrem(v23, UINT64_C(8), 0);
            v27 = (v26) % UINT64_C(8);
            v28 = v7.data[v27];
            v29 = mk_i_udivrem(v23, UINT64_C(8), 1);
            v30 = mk_i_narrow((uint64_t)(v29), 32);
            v31 = mk_i_narrow((uint64_t)(UINT64_C(7)) - (uint64_t)(v30), 32);
            v32 = mk_i_narrow((uint64_t)(v31) * (uint64_t)(UINT64_C(8)), 32);
            v33 = mk_i_shr(v28, v32, 64, 0);
            v34 = mk_i_narrow((uint64_t)(v33), 8);
            (*v1).data[v25] = v34;
            v35 = v23;
            v36 = mk_i_narrow((uint64_t)(v35) + (uint64_t)(UINT64_C(1)), 64);
            v23 = v36;
        }
    }
    return 1;
}
static mk_a64_uint8_t mk_fn33(mk_s3 *v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a128_uint8_t v2, v9;
    MK_UNUSED_LOCAL mk_a64_uint8_t v17;
    MK_UNUSED_LOCAL mk_a8_uint64_t v1;
    MK_UNUSED_LOCAL uint32_t v25, v26, v27;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v6, v7, v10, v11, v12, v13, v14, v15, v16, v18, v20, v21, v22;
    MK_UNUSED_LOCAL uint64_t v23, v24, v28, v30, v31;
    MK_UNUSED_LOCAL uint8_t v8, v19, v29;
    v1 = (*v0).f1;
    v2 = (*v0).f2;
    v3 = (*v0).f3;
    v4 = mk_i_udivrem(v3, UINT64_C(128), 1);
    v5 = mk_i_narrow((uint64_t)(v4), 64);
    v6 = (v5) % UINT64_C(128);
    v2.data[v6] = UINT64_C(128);
    v7 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
    (void)mk_fn37(&(v2), v7);
    v8 = ((uint64_t)(v5) >= (uint64_t)(UINT64_C(112)));
    if (v8) {
        (void)mk_fn36(&(v1), &(v2));
        for (size_t i = 0; i < 128; ++i) {
            v9.data[i] = UINT64_C(0);
        }
        v2 = v9;
    }
    v10 = (*v0).f4;
    v11 = mk_i_narrow((uint64_t)(v10) << ((uint64_t)(UINT64_C(3)) & 63U), 64);
    v12 = (*v0).f3;
    v13 = mk_i_shr(v12, UINT64_C(61), 64, 0);
    v14 = mk_i_narrow((uint64_t)(v11) | (uint64_t)(v13), 64);
    v15 = (*v0).f3;
    v16 = mk_i_narrow((uint64_t)(v15) << ((uint64_t)(UINT64_C(3)) & 63U), 64);
    (void)mk_fn38(&(v2), v14, v16);
    (void)mk_fn36(&(v1), &(v2));
    for (size_t i = 0; i < 64; ++i) {
        v17.data[i] = UINT64_C(0);
    }
    v18 = UINT64_C(0);
    for (;;) {
        v19 = ((uint64_t)(v18) < (uint64_t)(UINT64_C(64)));
        if (!(v19)) break;
        v20 = (v18) % UINT64_C(64);
        v21 = mk_i_udivrem(v18, UINT64_C(8), 0);
        v22 = (v21) % UINT64_C(8);
        v23 = v1.data[v22];
        v24 = mk_i_udivrem(v18, UINT64_C(8), 1);
        v25 = mk_i_narrow((uint64_t)(v24), 32);
        v26 = mk_i_narrow((uint64_t)(UINT64_C(7)) - (uint64_t)(v25), 32);
        v27 = mk_i_narrow((uint64_t)(v26) * (uint64_t)(UINT64_C(8)), 32);
        v28 = mk_i_shr(v23, v27, 64, 0);
        v29 = mk_i_narrow((uint64_t)(v28), 8);
        v17.data[v20] = v29;
        v30 = v18;
        v31 = mk_i_narrow((uint64_t)(v30) + (uint64_t)(UINT64_C(1)), 64);
        v18 = v31;
    }
    return v17;
}
static uint8_t mk_fn34(mk_e2 v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    mk_s3 v3;
    (void)&v3;
    mk_s3 v4;
    (void)&v4;
    uint8_t v5;
    (void)&v5;
    v3 = mk_fn29(v0);
    v4 = v3;
    (void)mk_fn31(&(v4), &((*v1)));
    v5 = mk_fn32(&(v4), &((*v2)));
    return v5;
}
static uint64_t mk_fn35(uint64_t v0, uint32_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint32_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    v2 = mk_i_shr(v0, v1, 64, 0);
    v3 = mk_i_narrow((uint64_t)(UINT64_C(64)) - (uint64_t)(v1), 32);
    v4 = mk_i_narrow((uint64_t)(v0) << ((uint64_t)(v3) & 63U), 64);
    v5 = mk_i_narrow((uint64_t)(v2) | (uint64_t)(v4), 64);
    return v5;
}
static mk_unit mk_fn36(mk_a8_uint64_t *v0, mk_a128_uint8_t *v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a80_uint64_t v2;
    MK_UNUSED_LOCAL uint64_t v3, v5, v6, v7, v8, v9, v10, v11, v13, v14, v15, v16, v18, v19, v20, v21;
    MK_UNUSED_LOCAL uint64_t v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37;
    MK_UNUSED_LOCAL uint64_t v38, v39, v40, v41, v42, v43, v44, v45, v47, v49, v51, v53, v55, v57, v59, v61;
    MK_UNUSED_LOCAL uint64_t v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79;
    MK_UNUSED_LOCAL uint64_t v80, v81, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95;
    MK_UNUSED_LOCAL uint64_t v98, v99, v102, v103, v106, v107, v110, v111, v114, v115, v118, v119, v122, v123, v126, v127;
    MK_UNUSED_LOCAL uint8_t v4, v12, v17, v63;
    for (size_t i = 0; i < 80; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    v3 = UINT64_C(0);
    for (;;) {
        v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(128)));
        if (!(v4)) break;
        v5 = mk_i_udivrem(v3, UINT64_C(8), 0);
        v6 = (v5) % UINT64_C(80);
        v7 = mk_i_udivrem(v3, UINT64_C(8), 0);
        v8 = (v7) % UINT64_C(80);
        v9 = v2.data[v8];
        v10 = mk_i_narrow((uint64_t)(v9) << ((uint64_t)(UINT64_C(8)) & 63U), 64);
        v11 = (v3) % UINT64_C(128);
        v12 = (*v1).data[v11];
        v13 = mk_i_narrow((uint64_t)(v12), 64);
        v14 = mk_i_narrow((uint64_t)(v10) | (uint64_t)(v13), 64);
        v2.data[v6] = v14;
        v15 = v3;
        v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v16;
    }
    v3 = UINT64_C(16);
    for (;;) {
        v17 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(80)));
        if (!(v17)) break;
        v18 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(15)), 64);
        v19 = (v18) % UINT64_C(80);
        v20 = v2.data[v19];
        v21 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(2)), 64);
        v22 = (v21) % UINT64_C(80);
        v23 = v2.data[v22];
        v24 = mk_fn35(v20, UINT64_C(1));
        v25 = mk_fn35(v20, UINT64_C(8));
        v26 = mk_i_narrow((uint64_t)(v24) ^ (uint64_t)(v25), 64);
        v27 = mk_i_shr(v20, UINT64_C(7), 64, 0);
        v28 = mk_i_narrow((uint64_t)(v26) ^ (uint64_t)(v27), 64);
        v29 = mk_fn35(v23, UINT64_C(19));
        v30 = mk_fn35(v23, UINT64_C(61));
        v31 = mk_i_narrow((uint64_t)(v29) ^ (uint64_t)(v30), 64);
        v32 = mk_i_shr(v23, UINT64_C(6), 64, 0);
        v33 = mk_i_narrow((uint64_t)(v31) ^ (uint64_t)(v32), 64);
        v34 = (v3) % UINT64_C(80);
        v35 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(16)), 64);
        v36 = (v35) % UINT64_C(80);
        v37 = v2.data[v36];
        v38 = mk_i_narrow((uint64_t)(v37) + (uint64_t)(v28), 64);
        v39 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(7)), 64);
        v40 = (v39) % UINT64_C(80);
        v41 = v2.data[v40];
        v42 = mk_i_narrow((uint64_t)(v38) + (uint64_t)(v41), 64);
        v43 = mk_i_narrow((uint64_t)(v42) + (uint64_t)(v33), 64);
        v2.data[v34] = v43;
        v44 = v3;
        v45 = mk_i_narrow((uint64_t)(v44) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v45;
    }
    v47 = (*v0).data[0];
    v49 = (*v0).data[1];
    v51 = (*v0).data[2];
    v53 = (*v0).data[3];
    v55 = (*v0).data[4];
    v57 = (*v0).data[5];
    v59 = (*v0).data[6];
    v61 = (*v0).data[7];
    v3 = UINT64_C(0);
    for (;;) {
        v63 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(80)));
        if (!(v63)) break;
        v64 = mk_fn35(v55, UINT64_C(14));
        v65 = mk_fn35(v55, UINT64_C(18));
        v66 = mk_i_narrow((uint64_t)(v64) ^ (uint64_t)(v65), 64);
        v67 = mk_fn35(v55, UINT64_C(41));
        v68 = mk_i_narrow((uint64_t)(v66) ^ (uint64_t)(v67), 64);
        v69 = mk_i_narrow((uint64_t)(v55) & (uint64_t)(v57), 64);
        v70 = mk_i_narrow(~(uint64_t)(v55), 64);
        v71 = mk_i_narrow((uint64_t)(v70) & (uint64_t)(v59), 64);
        v72 = mk_i_narrow((uint64_t)(v69) ^ (uint64_t)(v71), 64);
        v73 = mk_i_narrow((uint64_t)(v61) + (uint64_t)(v68), 64);
        v74 = mk_i_narrow((uint64_t)(v73) + (uint64_t)(v72), 64);
        v75 = (v3) % UINT64_C(80);
        v76 = mk_table1.data[v75];
        v77 = mk_i_narrow((uint64_t)(v74) + (uint64_t)(v76), 64);
        v78 = (v3) % UINT64_C(80);
        v79 = v2.data[v78];
        v80 = mk_i_narrow((uint64_t)(v77) + (uint64_t)(v79), 64);
        v81 = mk_fn35(v47, UINT64_C(28));
        v82 = mk_fn35(v47, UINT64_C(34));
        v83 = mk_i_narrow((uint64_t)(v81) ^ (uint64_t)(v82), 64);
        v84 = mk_fn35(v47, UINT64_C(39));
        v85 = mk_i_narrow((uint64_t)(v83) ^ (uint64_t)(v84), 64);
        v86 = mk_i_narrow((uint64_t)(v47) & (uint64_t)(v49), 64);
        v87 = mk_i_narrow((uint64_t)(v47) & (uint64_t)(v51), 64);
        v88 = mk_i_narrow((uint64_t)(v47) & (uint64_t)(mk_i_narrow((uint64_t)(v49) ^ (uint64_t)(v51), 64)), 64);
        v89 = mk_i_narrow((uint64_t)(v49) & (uint64_t)(v51), 64);
        v90 = mk_i_narrow((uint64_t)(v88) ^ (uint64_t)(v89), 64);
        v91 = mk_i_narrow((uint64_t)(v85) + (uint64_t)(v90), 64);
        v61 = v59;
        v59 = v57;
        v57 = v55;
        v92 = mk_i_narrow((uint64_t)(v53) + (uint64_t)(v80), 64);
        v55 = v92;
        v53 = v51;
        v51 = v49;
        v49 = v47;
        v93 = mk_i_narrow((uint64_t)(v80) + (uint64_t)(v91), 64);
        v47 = v93;
        v94 = v3;
        v95 = mk_i_narrow((uint64_t)(v94) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v95;
    }
    v98 = (*v0).data[0];
    v99 = mk_i_narrow((uint64_t)(v98) + (uint64_t)(v47), 64);
    (*v0).data[0] = v99;
    v102 = (*v0).data[1];
    v103 = mk_i_narrow((uint64_t)(v102) + (uint64_t)(v49), 64);
    (*v0).data[1] = v103;
    v106 = (*v0).data[2];
    v107 = mk_i_narrow((uint64_t)(v106) + (uint64_t)(v51), 64);
    (*v0).data[2] = v107;
    v110 = (*v0).data[3];
    v111 = mk_i_narrow((uint64_t)(v110) + (uint64_t)(v53), 64);
    (*v0).data[3] = v111;
    v114 = (*v0).data[4];
    v115 = mk_i_narrow((uint64_t)(v114) + (uint64_t)(v55), 64);
    (*v0).data[4] = v115;
    v118 = (*v0).data[5];
    v119 = mk_i_narrow((uint64_t)(v118) + (uint64_t)(v57), 64);
    (*v0).data[5] = v119;
    v122 = (*v0).data[6];
    v123 = mk_i_narrow((uint64_t)(v122) + (uint64_t)(v59), 64);
    (*v0).data[6] = v123;
    v126 = (*v0).data[7];
    v127 = mk_i_narrow((uint64_t)(v126) + (uint64_t)(v61), 64);
    (*v0).data[7] = v127;
    return (mk_unit){0};
}
static mk_unit mk_fn37(mk_a128_uint8_t *v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    v2 = v1;
    if (v2 < UINT64_C(128) && mk_bulk_fill8(((*v0).data + v2), NULL, UINT64_C(128) - v2, (const uint64_t[]){UINT64_C(0)})) v2 = UINT64_C(128);
    for (;;) {
        v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(128)));
        if (!(v3)) break;
        v4 = (v2) % UINT64_C(128);
        (*v0).data[v4] = UINT64_C(0);
        v5 = v2;
        v6 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v6;
    }
    return (mk_unit){0};
}
static mk_unit mk_fn38(mk_a128_uint8_t *v0, uint64_t v1, uint64_t v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL uint32_t v7, v8, v13, v14;
    MK_UNUSED_LOCAL uint64_t v3, v5, v6, v9, v11, v12, v15, v17, v18;
    MK_UNUSED_LOCAL uint8_t v4, v10, v16;
    v3 = UINT64_C(0);
    MK_UNROLL_LOOP
    for (;;) {
        v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(8)));
        if (!(v4)) break;
        v5 = mk_i_narrow((uint64_t)(UINT64_C(119)) - (uint64_t)(v3), 64);
        v6 = (v5) % UINT64_C(128);
        v7 = mk_i_narrow((uint64_t)(v3), 32);
        v8 = mk_i_narrow((uint64_t)(v7) * (uint64_t)(UINT64_C(8)), 32);
        v9 = mk_i_shr(v1, v8, 64, 0);
        v10 = mk_i_narrow((uint64_t)(v9), 8);
        (*v0).data[v6] = v10;
        v11 = mk_i_narrow((uint64_t)(UINT64_C(127)) - (uint64_t)(v3), 64);
        v12 = (v11) % UINT64_C(128);
        v13 = mk_i_narrow((uint64_t)(v3), 32);
        v14 = mk_i_narrow((uint64_t)(v13) * (uint64_t)(UINT64_C(8)), 32);
        v15 = mk_i_shr(v2, v14, 64, 0);
        v16 = mk_i_narrow((uint64_t)(v15), 8);
        (*v0).data[v12] = v16;
        v17 = v3;
        v18 = mk_i_narrow((uint64_t)(v17) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v18;
    }
    return (mk_unit){0};
}
static mk_unit mk_fn39(void) {
    MK_UNUSED_LOCAL mk_a111_uint8_t v0;
    MK_UNUSED_LOCAL mk_a112_uint8_t v6;
    MK_UNUSED_LOCAL mk_a128_uint8_t v12;
    MK_UNUSED_LOCAL mk_a129_uint8_t v18;
    MK_UNUSED_LOCAL mk_a28_uint8_t v13, v17;
    MK_UNUSED_LOCAL mk_a32_uint8_t v19, v23;
    MK_UNUSED_LOCAL mk_a48_uint8_t v1, v5;
    MK_UNUSED_LOCAL mk_a64_uint8_t v7, v11;
    MK_UNUSED_LOCAL mk_e2 v2, v8, v14, v20;
    MK_UNUSED_LOCAL uint8_t v4, v10, v16, v22;
    for (size_t i = 0; i < 111; ++i) {
        v0.data[i] = UINT64_C(97);
    }
    for (size_t i = 0; i < 48; ++i) {
        v1.data[i] = UINT64_C(0);
    }
    v2 = (mk_e2){ .tag = UINT32_C(0) };
    v4 = mk_fn34(v2, &(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(111) }, &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(48) });
    v5 = (mk_a48_uint8_t){ .data = { UINT64_C(60), UINT64_C(55), UINT64_C(149), UINT64_C(80), UINT64_C(81), UINT64_C(203), UINT64_C(92), UINT64_C(48), UINT64_C(38), UINT64_C(249), UINT64_C(77), UINT64_C(85), UINT64_C(29), UINT64_C(91), UINT64_C(94), UINT64_C(42), UINT64_C(195), UINT64_C(141), UINT64_C(87), UINT64_C(42), UINT64_C(228), UINT64_C(224), UINT64_C(113), UINT64_C(114), UINT64_C(8), UINT64_C(95), UINT64_C(237), UINT64_C(129), UINT64_C(248), UINT64_C(70), UINT64_C(107), UINT64_C(143), UINT64_C(144), UINT64_C(220), UINT64_C(35), UINT64_C(168), UINT64_C(255), UINT64_C(205), UINT64_C(234), UINT64_C(11), UINT64_C(141), UINT64_C(142), UINT64_C(88), UINT64_C(232), UINT64_C(253), UINT64_C(172), UINT64_C(200), UINT64_C(10) } };
    for (size_t i = 0; i < 112; ++i) {
        v6.data[i] = UINT64_C(97);
    }
    for (size_t i = 0; i < 64; ++i) {
        v7.data[i] = UINT64_C(0);
    }
    v8 = (mk_e2){ .tag = UINT32_C(1) };
    v10 = mk_fn34(v8, &(mk_slice_uint8_t){ .data = v6.data, .len = UINT64_C(112) }, &(mk_slice_uint8_t){ .data = v7.data, .len = UINT64_C(64) });
    v11 = (mk_a64_uint8_t){ .data = { UINT64_C(192), UINT64_C(29), UINT64_C(8), UINT64_C(14), UINT64_C(253), UINT64_C(73), UINT64_C(39), UINT64_C(118), UINT64_C(161), UINT64_C(196), UINT64_C(59), UINT64_C(210), UINT64_C(61), UINT64_C(217), UINT64_C(157), UINT64_C(10), UINT64_C(46), UINT64_C(98), UINT64_C(109), UINT64_C(72), UINT64_C(30), UINT64_C(22), UINT64_C(120), UINT64_C(46), UINT64_C(117), UINT64_C(213), UINT64_C(76), UINT64_C(37), UINT64_C(3), UINT64_C(181), UINT64_C(220), UINT64_C(50), UINT64_C(189), UINT64_C(5), UINT64_C(240), UINT64_C(241), UINT64_C(186), UINT64_C(51), UINT64_C(229), UINT64_C(104), UINT64_C(184), UINT64_C(143), UINT64_C(210), UINT64_C(217), UINT64_C(112), UINT64_C(146), UINT64_C(155), UINT64_C(113), UINT64_C(158), UINT64_C(203), UINT64_C(177), UINT64_C(82), UINT64_C(245), UINT64_C(143), UINT64_C(19), UINT64_C(10), UINT64_C(64), UINT64_C(124), UINT64_C(136), UINT64_C(48), UINT64_C(96), UINT64_C(75), UINT64_C(112), UINT64_C(202) } };
    for (size_t i = 0; i < 128; ++i) {
        v12.data[i] = UINT64_C(97);
    }
    for (size_t i = 0; i < 28; ++i) {
        v13.data[i] = UINT64_C(0);
    }
    v14 = (mk_e2){ .tag = UINT32_C(2) };
    v16 = mk_fn34(v14, &(mk_slice_uint8_t){ .data = v12.data, .len = UINT64_C(128) }, &(mk_slice_uint8_t){ .data = v13.data, .len = UINT64_C(28) });
    v17 = (mk_a28_uint8_t){ .data = { UINT64_C(38), UINT64_C(27), UINT64_C(148), UINT64_C(188), UINT64_C(186), UINT64_C(85), UINT64_C(66), UINT64_C(100), UINT64_C(179), UINT64_C(183), UINT64_C(56), UINT64_C(233), UINT64_C(224), UINT64_C(158), UINT64_C(125), UINT64_C(198), UINT64_C(138), UINT64_C(200), UINT64_C(224), UINT64_C(180), UINT64_C(200), UINT64_C(81), UINT64_C(127), UINT64_C(233), UINT64_C(187), UINT64_C(124), UINT64_C(54), UINT64_C(23) } };
    for (size_t i = 0; i < 129; ++i) {
        v18.data[i] = UINT64_C(97);
    }
    for (size_t i = 0; i < 32; ++i) {
        v19.data[i] = UINT64_C(0);
    }
    v20 = (mk_e2){ .tag = UINT32_C(3) };
    v22 = mk_fn34(v20, &(mk_slice_uint8_t){ .data = v18.data, .len = UINT64_C(129) }, &(mk_slice_uint8_t){ .data = v19.data, .len = UINT64_C(32) });
    v23 = (mk_a32_uint8_t){ .data = { UINT64_C(251), UINT64_C(144), UINT64_C(53), UINT64_C(201), UINT64_C(0), UINT64_C(158), UINT64_C(212), UINT64_C(166), UINT64_C(14), UINT64_C(55), UINT64_C(81), UINT64_C(3), UINT64_C(57), UINT64_C(235), UINT64_C(219), UINT64_C(28), UINT64_C(119), UINT64_C(19), UINT64_C(57), UINT64_C(243), UINT64_C(10), UINT64_C(165), UINT64_C(129), UINT64_C(213), UINT64_C(222), UINT64_C(163), UINT64_C(105), UINT64_C(10), UINT64_C(82), UINT64_C(76), UINT64_C(35), UINT64_C(241) } };
    return (mk_unit){0};
}
static mk_unit mk_fn40(void) {
    MK_UNUSED_LOCAL mk_a127_uint8_t v3;
    MK_UNUSED_LOCAL mk_a1_uint8_t v4;
    MK_UNUSED_LOCAL mk_a63_uint8_t v5, v6;
    MK_UNUSED_LOCAL mk_a64_uint8_t v9, v12;
    MK_UNUSED_LOCAL mk_e2 v0;
    MK_UNUSED_LOCAL mk_s3 v1, v2;
    MK_UNUSED_LOCAL uint8_t v8, v11;
    v0 = (mk_e2){ .tag = UINT32_C(1) };
    v1 = mk_fn29(v0);
    v2 = v1;
    for (size_t i = 0; i < 127; ++i) {
        v3.data[i] = UINT64_C(97);
    }
    v4 = (mk_a1_uint8_t){ .data = { UINT64_C(97) } };
    (void)mk_fn31(&(v2), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(127) });
    for (size_t i = 0; i < 63; ++i) {
        v5.data[i] = UINT64_C(165);
    }
    v6 = v5;
    v8 = mk_fn32(&(v2), &(mk_slice_uint8_t){ .data = v5.data, .len = UINT64_C(63) });
    (void)mk_fn31(&(v2), &(mk_slice_uint8_t){ .data = v4.data, .len = UINT64_C(1) });
    for (size_t i = 0; i < 64; ++i) {
        v9.data[i] = UINT64_C(0);
    }
    v11 = mk_fn32(&(v2), &(mk_slice_uint8_t){ .data = v9.data, .len = UINT64_C(64) });
    v12 = (mk_a64_uint8_t){ .data = { UINT64_C(183), UINT64_C(61), UINT64_C(25), UINT64_C(41), UINT64_C(170), UINT64_C(97), UINT64_C(89), UINT64_C(52), UINT64_C(230), UINT64_C(26), UINT64_C(135), UINT64_C(21), UINT64_C(150), UINT64_C(179), UINT64_C(243), UINT64_C(179), UINT64_C(51), UINT64_C(89), UINT64_C(244), UINT64_C(43), UINT64_C(129), UINT64_C(117), UINT64_C(96), UINT64_C(46), UINT64_C(137), UINT64_C(247), UINT64_C(224), UINT64_C(110), UINT64_C(95), UINT64_C(101), UINT64_C(138), UINT64_C(36), UINT64_C(54), UINT64_C(103), UINT64_C(128), UINT64_C(126), UINT64_C(211), UINT64_C(0), UINT64_C(49), UINT64_C(75), UINT64_C(149), UINT64_C(202), UINT64_C(205), UINT64_C(213), UINT64_C(121), UINT64_C(243), UINT64_C(227), UINT64_C(58), UINT64_C(189), UINT64_C(251), UINT64_C(227), UINT64_C(81), UINT64_C(144), UINT64_C(149), UINT64_C(25), UINT64_C(168), UINT64_C(70), UINT64_C(212), UINT64_C(101), UINT64_C(197), UINT64_C(149), UINT64_C(130), UINT64_C(243), UINT64_C(33) } };
    return (mk_unit){0};
}
static mk_unit mk_fn41(void) {
    MK_UNUSED_LOCAL mk_a3_uint8_t v14;
    MK_UNUSED_LOCAL mk_a4_uint8_t v3;
    MK_UNUSED_LOCAL mk_e2 v0, v4, v11;
    MK_UNUSED_LOCAL mk_s3 v1, v2, v5, v6, v12, v13;
    MK_UNUSED_LOCAL uint8_t v8, v10;
    v0 = (mk_e2){ .tag = UINT32_C(1) };
    v1 = mk_fn29(v0);
    v2 = v1;
    v3 = (mk_a4_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99), UINT64_C(33) } };
    v4 = (mk_e2){ .tag = UINT32_C(1) };
    v5 = mk_fn29(v4);
    v6 = v5;
    v8 = mk_fn30(&(v2), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(4) }, UINT64_C(5));
    v10 = mk_fn30(&(v2), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(4) }, UINT64_C(3));
    v11 = (mk_e2){ .tag = UINT32_C(1) };
    v12 = mk_fn29(v11);
    v13 = v12;
    v14 = (mk_a3_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99) } };
    (void)mk_fn31(&(v13), &(mk_slice_uint8_t){ .data = v14.data, .len = UINT64_C(3) });
    return (mk_unit){0};
}
static mk_s4 mk_fn42(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    MK_UNUSED_LOCAL mk_a32_uint8_t v1, v4;
    MK_UNUSED_LOCAL mk_a64_uint8_t v5, v6;
    MK_UNUSED_LOCAL mk_s1 v17, v18;
    MK_UNUSED_LOCAL mk_s4 v19;
    MK_UNUSED_LOCAL uint64_t v2, v7, v11, v13, v15, v16;
    MK_UNUSED_LOCAL uint8_t v3, v8, v10, v12, v14;
    v1 = (mk_a32_uint8_t){ .data = { UINT64_C(227), UINT64_C(176), UINT64_C(196), UINT64_C(66), UINT64_C(152), UINT64_C(252), UINT64_C(28), UINT64_C(20), UINT64_C(154), UINT64_C(251), UINT64_C(244), UINT64_C(200), UINT64_C(153), UINT64_C(111), UINT64_C(185), UINT64_C(36), UINT64_C(39), UINT64_C(174), UINT64_C(65), UINT64_C(228), UINT64_C(100), UINT64_C(155), UINT64_C(147), UINT64_C(76), UINT64_C(164), UINT64_C(149), UINT64_C(153), UINT64_C(27), UINT64_C(120), UINT64_C(82), UINT64_C(184), UINT64_C(85) } };
    v2 = (*v0).len;
    v3 = ((uint64_t)(v2) > (uint64_t)(UINT64_C(64)));
    if (v3) {
        v4 = mk_fn21(&((*v0)));
        v1 = v4;
    }
    for (size_t i = 0; i < 64; ++i) {
        v5.data[i] = UINT64_C(0);
    }
    for (size_t i = 0; i < 64; ++i) {
        v6.data[i] = UINT64_C(0);
    }
    v7 = UINT64_C(0);
    for (;;) {
        v8 = ((uint64_t)(v7) < (uint64_t)(UINT64_C(64)));
        if (!(v8)) break;
        v10 = mk_fn48(&((*v0)), &(v1), v7);
        v11 = (v7) % UINT64_C(64);
        v12 = mk_i_narrow((uint64_t)(v10) ^ (uint64_t)(UINT64_C(54)), 8);
        v5.data[v11] = v12;
        v13 = (v7) % UINT64_C(64);
        v14 = mk_i_narrow((uint64_t)(v10) ^ (uint64_t)(UINT64_C(92)), 8);
        v6.data[v13] = v14;
        v15 = v7;
        v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v16;
    }
    v17 = mk_fn17();
    v18 = v17;
    (void)mk_fn19(&(v18), &(mk_slice_uint8_t){ .data = v5.data, .len = UINT64_C(64) });
    v19 = (mk_s4){ v18, v6 };
    return v19;
}
static mk_unit mk_fn43(mk_s4 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)mk_fn19(&((*v0).f0), &((*v1)));
    return (mk_unit){0};
}
static mk_a32_uint8_t mk_fn44(mk_s4 *v0) {
    (void)&v0;
    mk_a32_uint8_t v1;
    (void)&v1;
    mk_a32_uint8_t v2;
    (void)&v2;
    mk_s1 v3;
    (void)&v3;
    mk_s1 v4;
    (void)&v4;
    mk_a32_uint8_t v5;
    (void)&v5;
    v1 = mk_fn20(&((*v0).f0));
    v2 = v1;
    v3 = mk_fn17();
    v4 = v3;
    (void)mk_fn19(&(v4), &(mk_slice_uint8_t){ .data = (*v0).f1.data, .len = UINT64_C(64) });
    (void)mk_fn19(&(v4), &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(32) });
    v5 = mk_fn20(&(v4));
    return v5;
}
static mk_a32_uint8_t mk_fn45(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_s4 v2;
    (void)&v2;
    mk_s4 v3;
    (void)&v3;
    mk_a32_uint8_t v4;
    (void)&v4;
    v2 = mk_fn42(&((*v0)));
    v3 = v2;
    (void)mk_fn43(&(v3), &((*v1)));
    v4 = mk_fn44(&(v3));
    return v4;
}
static uint8_t mk_fn46(mk_s4 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_a32_uint8_t v2;
    (void)&v2;
    mk_a32_uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v2 = mk_fn44(&((*v0)));
    v3 = v2;
    v4 = mk_fn47(&(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(32) }, &((*v1)));
    return v4;
}
static uint8_t mk_fn47(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL uint64_t v2, v3, v5, v6, v7, v9, v11, v13, v14, v15, v16;
    MK_UNUSED_LOCAL uint8_t v4, v8, v10, v12, v17;
    v2 = (*v0).len;
    v3 = (*v1).len;
    v4 = !(((v2) == (v3)));
    if (v4) {
        return 0;
    }
    v5 = UINT64_C(0);
    v6 = UINT64_C(0);
    if (v0->len <= v1->len) {
        for (;;) {
            v7 = (*v0).len;
            v8 = ((uint64_t)(v6) < (uint64_t)(v7));
            if (!(v8)) break;
            v9 = v6;
            v10 = (*v0).data[v9];
            v11 = v6;
            v12 = (*v1).data[v11];
            v13 = mk_fn49(v10, v12);
            v14 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(v13), 64);
            v5 = v14;
            v15 = v6;
            v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
            v6 = v16;
        }
    }
    else {
        for (;;) {
            v7 = (*v0).len;
            v8 = ((uint64_t)(v6) < (uint64_t)(v7));
            if (!(v8)) break;
            v9 = ((v6) < (*v0).len ? (v6) : (v6) % ((*v0).len + ((*v0).len == 0)));
            v10 = (*v0).data[v9];
            v11 = ((v6) < (*v1).len ? (v6) : (v6) % ((*v1).len + ((*v1).len == 0)));
            v12 = (*v1).data[v11];
            v13 = mk_fn49(v10, v12);
            v14 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(v13), 64);
            v5 = v14;
            v15 = v6;
            v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
            v6 = v16;
        }
    }
    v17 = ((v5) == (UINT64_C(0)));
    return v17;
}
static uint8_t mk_fn48(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, uint64_t v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL uint64_t v3, v8, v9, v12;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v7, v10, v11;
    v3 = (*v0).len;
    v4 = ((uint64_t)(v3) > (uint64_t)(UINT64_C(64)));
    if (v4) {
        v6 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(32)));
        if (v6) {
            v8 = (v2) % UINT64_C(32);
            v7 = (*v1).data[v8];
        }
        else {
            v7 = UINT64_C(0);
        }
        v5 = v7;
    }
    else {
        v9 = (*v0).len;
        v10 = ((uint64_t)(v2) < (uint64_t)(v9));
        if (v10) {
            v12 = ((v2) < (*v0).len ? (v2) : (v2) % ((*v0).len + ((*v0).len == 0)));
            v11 = (*v0).data[v12];
        }
        else {
            v11 = UINT64_C(0);
        }
        v5 = v11;
    }
    return v5;
}
static uint64_t mk_fn49(uint8_t v0, uint8_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint64_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    uint64_t v7;
    (void)&v7;
    uint64_t v8;
    (void)&v8;
    v2 = mk_i_narrow((uint64_t)(v0), 64);
    v3 = mk_i_narrow((uint64_t)(v2) + (uint64_t)(UINT64_C(256)), 64);
    v4 = mk_i_narrow((uint64_t)(v1), 64);
    v5 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(v4), 64);
    v6 = mk_i_udivrem(v5, UINT64_C(256), 1);
    v7 = mk_i_narrow((uint64_t)(v6) + (uint64_t)(UINT64_C(255)), 64);
    v8 = mk_i_udivrem(v7, UINT64_C(256), 0);
    return v8;
}
static mk_unit mk_fn50(void) {
    mk_a131_uint8_t v0;
    (void)&v0;
    mk_a54_uint8_t v1;
    (void)&v1;
    mk_a32_uint8_t v2;
    (void)&v2;
    mk_a32_uint8_t v3;
    (void)&v3;
    mk_s4 v4;
    (void)&v4;
    mk_s4 v5;
    (void)&v5;
    uint8_t v7;
    (void)&v7;
    for (size_t i = 0; i < 131; ++i) {
        v0.data[i] = UINT64_C(170);
    }
    v1 = (mk_a54_uint8_t){ .data = { UINT64_C(84), UINT64_C(101), UINT64_C(115), UINT64_C(116), UINT64_C(32), UINT64_C(85), UINT64_C(115), UINT64_C(105), UINT64_C(110), UINT64_C(103), UINT64_C(32), UINT64_C(76), UINT64_C(97), UINT64_C(114), UINT64_C(103), UINT64_C(101), UINT64_C(114), UINT64_C(32), UINT64_C(84), UINT64_C(104), UINT64_C(97), UINT64_C(110), UINT64_C(32), UINT64_C(66), UINT64_C(108), UINT64_C(111), UINT64_C(99), UINT64_C(107), UINT64_C(45), UINT64_C(83), UINT64_C(105), UINT64_C(122), UINT64_C(101), UINT64_C(32), UINT64_C(75), UINT64_C(101), UINT64_C(121), UINT64_C(32), UINT64_C(45), UINT64_C(32), UINT64_C(72), UINT64_C(97), UINT64_C(115), UINT64_C(104), UINT64_C(32), UINT64_C(75), UINT64_C(101), UINT64_C(121), UINT64_C(32), UINT64_C(70), UINT64_C(105), UINT64_C(114), UINT64_C(115), UINT64_C(116) } };
    v2 = mk_fn45(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(131) }, &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(54) });
    v3 = v2;
    v4 = mk_fn42(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(131) });
    v5 = v4;
    (void)mk_fn43(&(v5), &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(54) });
    v7 = mk_fn46(&(v5), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(32) });
    return (mk_unit){0};
}
static mk_unit mk_fn51(void) {
    MK_UNUSED_LOCAL mk_a20_uint8_t v0;
    MK_UNUSED_LOCAL mk_a31_uint8_t v15;
    MK_UNUSED_LOCAL mk_a32_uint8_t v4, v5, v8;
    MK_UNUSED_LOCAL mk_a8_uint8_t v1;
    MK_UNUSED_LOCAL mk_s4 v2, v3;
    MK_UNUSED_LOCAL uint8_t v7, v11, v12, v14, v17;
    for (size_t i = 0; i < 20; ++i) {
        v0.data[i] = UINT64_C(11);
    }
    v1 = (mk_a8_uint8_t){ .data = { UINT64_C(72), UINT64_C(105), UINT64_C(32), UINT64_C(84), UINT64_C(104), UINT64_C(101), UINT64_C(114), UINT64_C(101) } };
    v2 = mk_fn42(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(20) });
    v3 = v2;
    (void)mk_fn43(&(v3), &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(8) });
    v4 = mk_fn44(&(v3));
    v5 = v4;
    v7 = mk_fn46(&(v3), &(mk_slice_uint8_t){ .data = v5.data, .len = UINT64_C(32) });
    v8 = v5;
    v11 = v8.data[31];
    v12 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 8);
    v8.data[31] = v12;
    v14 = mk_fn46(&(v3), &(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(32) });
    for (size_t i = 0; i < 31; ++i) {
        v15.data[i] = UINT64_C(0);
    }
    v17 = mk_fn46(&(v3), &(mk_slice_uint8_t){ .data = v15.data, .len = UINT64_C(31) });
    return (mk_unit){0};
}
static mk_s5 mk_fn52(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    MK_UNUSED_LOCAL mk_a20_uint8_t v1, v4;
    MK_UNUSED_LOCAL mk_a64_uint8_t v5, v6;
    MK_UNUSED_LOCAL mk_s0 v17, v18;
    MK_UNUSED_LOCAL mk_s5 v19;
    MK_UNUSED_LOCAL uint64_t v2, v7, v11, v13, v15, v16;
    MK_UNUSED_LOCAL uint8_t v3, v8, v10, v12, v14;
    v1 = (mk_a20_uint8_t){ .data = { UINT64_C(218), UINT64_C(57), UINT64_C(163), UINT64_C(238), UINT64_C(94), UINT64_C(107), UINT64_C(75), UINT64_C(13), UINT64_C(50), UINT64_C(85), UINT64_C(191), UINT64_C(239), UINT64_C(149), UINT64_C(96), UINT64_C(24), UINT64_C(144), UINT64_C(175), UINT64_C(216), UINT64_C(7), UINT64_C(9) } };
    v2 = (*v0).len;
    v3 = ((uint64_t)(v2) > (uint64_t)(UINT64_C(64)));
    if (v3) {
        v4 = mk_fn9(&((*v0)));
        v1 = v4;
    }
    for (size_t i = 0; i < 64; ++i) {
        v5.data[i] = UINT64_C(0);
    }
    for (size_t i = 0; i < 64; ++i) {
        v6.data[i] = UINT64_C(0);
    }
    v7 = UINT64_C(0);
    for (;;) {
        v8 = ((uint64_t)(v7) < (uint64_t)(UINT64_C(64)));
        if (!(v8)) break;
        v10 = mk_fn57(&((*v0)), &(v1), v7);
        v11 = (v7) % UINT64_C(64);
        v12 = mk_i_narrow((uint64_t)(v10) ^ (uint64_t)(UINT64_C(54)), 8);
        v5.data[v11] = v12;
        v13 = (v7) % UINT64_C(64);
        v14 = mk_i_narrow((uint64_t)(v10) ^ (uint64_t)(UINT64_C(92)), 8);
        v6.data[v13] = v14;
        v15 = v7;
        v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v16;
    }
    v17 = mk_fn6();
    v18 = v17;
    (void)mk_fn7(&(v18), &(mk_slice_uint8_t){ .data = v5.data, .len = UINT64_C(64) });
    v19 = (mk_s5){ v18, v6 };
    return v19;
}
static mk_unit mk_fn53(mk_s5 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)mk_fn7(&((*v0).f0), &((*v1)));
    return (mk_unit){0};
}
static mk_a20_uint8_t mk_fn54(mk_s5 *v0) {
    (void)&v0;
    mk_a20_uint8_t v1;
    (void)&v1;
    mk_a20_uint8_t v2;
    (void)&v2;
    mk_s0 v3;
    (void)&v3;
    mk_s0 v4;
    (void)&v4;
    mk_a20_uint8_t v5;
    (void)&v5;
    v1 = mk_fn8(&((*v0).f0));
    v2 = v1;
    v3 = mk_fn6();
    v4 = v3;
    (void)mk_fn7(&(v4), &(mk_slice_uint8_t){ .data = (*v0).f1.data, .len = UINT64_C(64) });
    (void)mk_fn7(&(v4), &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(20) });
    v5 = mk_fn8(&(v4));
    return v5;
}
static mk_a20_uint8_t mk_fn55(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_s5 v2;
    (void)&v2;
    mk_s5 v3;
    (void)&v3;
    mk_a20_uint8_t v4;
    (void)&v4;
    v2 = mk_fn52(&((*v0)));
    v3 = v2;
    (void)mk_fn53(&(v3), &((*v1)));
    v4 = mk_fn54(&(v3));
    return v4;
}
static uint8_t mk_fn56(mk_s5 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_a20_uint8_t v2;
    (void)&v2;
    mk_a20_uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v2 = mk_fn54(&((*v0)));
    v3 = v2;
    v4 = mk_fn47(&(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(20) }, &((*v1)));
    return v4;
}
static uint8_t mk_fn57(mk_slice_uint8_t *v0, mk_a20_uint8_t *v1, uint64_t v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL uint64_t v3, v8, v9, v12;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v7, v10, v11;
    v3 = (*v0).len;
    v4 = ((uint64_t)(v3) > (uint64_t)(UINT64_C(64)));
    if (v4) {
        v6 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(20)));
        if (v6) {
            v8 = (v2) % UINT64_C(20);
            v7 = (*v1).data[v8];
        }
        else {
            v7 = UINT64_C(0);
        }
        v5 = v7;
    }
    else {
        v9 = (*v0).len;
        v10 = ((uint64_t)(v2) < (uint64_t)(v9));
        if (v10) {
            v12 = ((v2) < (*v0).len ? (v2) : (v2) % ((*v0).len + ((*v0).len == 0)));
            v11 = (*v0).data[v12];
        }
        else {
            v11 = UINT64_C(0);
        }
        v5 = v11;
    }
    return v5;
}
static mk_unit mk_fn58(void) {
    MK_UNUSED_LOCAL mk_a19_uint8_t v15;
    MK_UNUSED_LOCAL mk_a20_uint8_t v0, v2, v3, v8;
    MK_UNUSED_LOCAL mk_a8_uint8_t v1;
    MK_UNUSED_LOCAL mk_s5 v4, v5;
    MK_UNUSED_LOCAL uint8_t v7, v11, v12, v14, v17;
    v0 = (mk_a20_uint8_t){ .data = { UINT64_C(49), UINT64_C(50), UINT64_C(51), UINT64_C(52), UINT64_C(53), UINT64_C(54), UINT64_C(55), UINT64_C(56), UINT64_C(57), UINT64_C(48), UINT64_C(49), UINT64_C(50), UINT64_C(51), UINT64_C(52), UINT64_C(53), UINT64_C(54), UINT64_C(55), UINT64_C(56), UINT64_C(57), UINT64_C(48) } };
    v1 = (mk_a8_uint8_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(1) } };
    v2 = mk_fn55(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(20) }, &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(8) });
    v3 = v2;
    v4 = mk_fn52(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(20) });
    v5 = v4;
    (void)mk_fn53(&(v5), &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(8) });
    v7 = mk_fn56(&(v5), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(20) });
    v8 = v3;
    v11 = v8.data[19];
    v12 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 8);
    v8.data[19] = v12;
    v14 = mk_fn56(&(v5), &(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(20) });
    for (size_t i = 0; i < 19; ++i) {
        v15.data[i] = UINT64_C(0);
    }
    v17 = mk_fn56(&(v5), &(mk_slice_uint8_t){ .data = v15.data, .len = UINT64_C(19) });
    return (mk_unit){0};
}
static mk_s6 mk_fn59(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    MK_UNUSED_LOCAL mk_a128_uint8_t v8, v9;
    MK_UNUSED_LOCAL mk_a64_uint8_t v1, v7;
    MK_UNUSED_LOCAL mk_e2 v4, v20;
    MK_UNUSED_LOCAL mk_s3 v5, v6, v21, v22;
    MK_UNUSED_LOCAL mk_s6 v23;
    MK_UNUSED_LOCAL uint64_t v2, v10, v14, v16, v18, v19;
    MK_UNUSED_LOCAL uint8_t v3, v11, v13, v15, v17;
    v1 = (mk_a64_uint8_t){ .data = { UINT64_C(207), UINT64_C(131), UINT64_C(225), UINT64_C(53), UINT64_C(126), UINT64_C(239), UINT64_C(184), UINT64_C(189), UINT64_C(241), UINT64_C(84), UINT64_C(40), UINT64_C(80), UINT64_C(214), UINT64_C(109), UINT64_C(128), UINT64_C(7), UINT64_C(214), UINT64_C(32), UINT64_C(228), UINT64_C(5), UINT64_C(11), UINT64_C(87), UINT64_C(21), UINT64_C(220), UINT64_C(131), UINT64_C(244), UINT64_C(169), UINT64_C(33), UINT64_C(211), UINT64_C(108), UINT64_C(233), UINT64_C(206), UINT64_C(71), UINT64_C(208), UINT64_C(209), UINT64_C(60), UINT64_C(93), UINT64_C(133), UINT64_C(242), UINT64_C(176), UINT64_C(255), UINT64_C(131), UINT64_C(24), UINT64_C(210), UINT64_C(135), UINT64_C(126), UINT64_C(236), UINT64_C(47), UINT64_C(99), UINT64_C(185), UINT64_C(49), UINT64_C(189), UINT64_C(71), UINT64_C(65), UINT64_C(122), UINT64_C(129), UINT64_C(165), UINT64_C(56), UINT64_C(50), UINT64_C(122), UINT64_C(249), UINT64_C(39), UINT64_C(218), UINT64_C(62) } };
    v2 = (*v0).len;
    v3 = ((uint64_t)(v2) > (uint64_t)(UINT64_C(128)));
    if (v3) {
        v4 = (mk_e2){ .tag = UINT32_C(1) };
        v5 = mk_fn29(v4);
        v6 = v5;
        (void)mk_fn31(&(v6), &((*v0)));
        v7 = mk_fn33(&(v6));
        v1 = v7;
    }
    for (size_t i = 0; i < 128; ++i) {
        v8.data[i] = UINT64_C(0);
    }
    for (size_t i = 0; i < 128; ++i) {
        v9.data[i] = UINT64_C(0);
    }
    v10 = UINT64_C(0);
    for (;;) {
        v11 = ((uint64_t)(v10) < (uint64_t)(UINT64_C(128)));
        if (!(v11)) break;
        v13 = mk_fn64(&((*v0)), &(v1), v10);
        v14 = (v10) % UINT64_C(128);
        v15 = mk_i_narrow((uint64_t)(v13) ^ (uint64_t)(UINT64_C(54)), 8);
        v8.data[v14] = v15;
        v16 = (v10) % UINT64_C(128);
        v17 = mk_i_narrow((uint64_t)(v13) ^ (uint64_t)(UINT64_C(92)), 8);
        v9.data[v16] = v17;
        v18 = v10;
        v19 = mk_i_narrow((uint64_t)(v18) + (uint64_t)(UINT64_C(1)), 64);
        v10 = v19;
    }
    v20 = (mk_e2){ .tag = UINT32_C(1) };
    v21 = mk_fn29(v20);
    v22 = v21;
    (void)mk_fn31(&(v22), &(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(128) });
    v23 = (mk_s6){ v22, v9 };
    return v23;
}
static mk_unit mk_fn60(mk_s6 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)mk_fn31(&((*v0).f0), &((*v1)));
    return (mk_unit){0};
}
static mk_a64_uint8_t mk_fn61(mk_s6 *v0) {
    (void)&v0;
    mk_a64_uint8_t v1;
    (void)&v1;
    mk_a64_uint8_t v2;
    (void)&v2;
    mk_e2 v3;
    (void)&v3;
    mk_s3 v4;
    (void)&v4;
    mk_s3 v5;
    (void)&v5;
    mk_a64_uint8_t v6;
    (void)&v6;
    v1 = mk_fn33(&((*v0).f0));
    v2 = v1;
    v3 = (mk_e2){ .tag = UINT32_C(1) };
    v4 = mk_fn29(v3);
    v5 = v4;
    (void)mk_fn31(&(v5), &(mk_slice_uint8_t){ .data = (*v0).f1.data, .len = UINT64_C(128) });
    (void)mk_fn31(&(v5), &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(64) });
    v6 = mk_fn33(&(v5));
    return v6;
}
static mk_a64_uint8_t mk_fn62(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_s6 v2;
    (void)&v2;
    mk_s6 v3;
    (void)&v3;
    mk_a64_uint8_t v4;
    (void)&v4;
    v2 = mk_fn59(&((*v0)));
    v3 = v2;
    (void)mk_fn60(&(v3), &((*v1)));
    v4 = mk_fn61(&(v3));
    return v4;
}
static uint8_t mk_fn63(mk_s6 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_a64_uint8_t v2;
    (void)&v2;
    mk_a64_uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v2 = mk_fn61(&((*v0)));
    v3 = v2;
    v4 = mk_fn47(&(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(64) }, &((*v1)));
    return v4;
}
static uint8_t mk_fn64(mk_slice_uint8_t *v0, mk_a64_uint8_t *v1, uint64_t v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL uint64_t v3, v8, v9, v12;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v7, v10, v11;
    v3 = (*v0).len;
    v4 = ((uint64_t)(v3) > (uint64_t)(UINT64_C(128)));
    if (v4) {
        v6 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(64)));
        if (v6) {
            v8 = (v2) % UINT64_C(64);
            v7 = (*v1).data[v8];
        }
        else {
            v7 = UINT64_C(0);
        }
        v5 = v7;
    }
    else {
        v9 = (*v0).len;
        v10 = ((uint64_t)(v2) < (uint64_t)(v9));
        if (v10) {
            v12 = ((v2) < (*v0).len ? (v2) : (v2) % ((*v0).len + ((*v0).len == 0)));
            v11 = (*v0).data[v12];
        }
        else {
            v11 = UINT64_C(0);
        }
        v5 = v11;
    }
    return v5;
}
static mk_unit mk_fn65(void) {
    MK_UNUSED_LOCAL mk_a131_uint8_t v0;
    MK_UNUSED_LOCAL mk_a54_uint8_t v1;
    MK_UNUSED_LOCAL mk_a63_uint8_t v15;
    MK_UNUSED_LOCAL mk_a64_uint8_t v2, v3, v8;
    MK_UNUSED_LOCAL mk_s6 v4, v5;
    MK_UNUSED_LOCAL uint8_t v7, v11, v12, v14, v17;
    for (size_t i = 0; i < 131; ++i) {
        v0.data[i] = UINT64_C(170);
    }
    v1 = (mk_a54_uint8_t){ .data = { UINT64_C(84), UINT64_C(101), UINT64_C(115), UINT64_C(116), UINT64_C(32), UINT64_C(85), UINT64_C(115), UINT64_C(105), UINT64_C(110), UINT64_C(103), UINT64_C(32), UINT64_C(76), UINT64_C(97), UINT64_C(114), UINT64_C(103), UINT64_C(101), UINT64_C(114), UINT64_C(32), UINT64_C(84), UINT64_C(104), UINT64_C(97), UINT64_C(110), UINT64_C(32), UINT64_C(66), UINT64_C(108), UINT64_C(111), UINT64_C(99), UINT64_C(107), UINT64_C(45), UINT64_C(83), UINT64_C(105), UINT64_C(122), UINT64_C(101), UINT64_C(32), UINT64_C(75), UINT64_C(101), UINT64_C(121), UINT64_C(32), UINT64_C(45), UINT64_C(32), UINT64_C(72), UINT64_C(97), UINT64_C(115), UINT64_C(104), UINT64_C(32), UINT64_C(75), UINT64_C(101), UINT64_C(121), UINT64_C(32), UINT64_C(70), UINT64_C(105), UINT64_C(114), UINT64_C(115), UINT64_C(116) } };
    v2 = mk_fn62(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(131) }, &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(54) });
    v3 = v2;
    v4 = mk_fn59(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(131) });
    v5 = v4;
    (void)mk_fn60(&(v5), &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(54) });
    v7 = mk_fn63(&(v5), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(64) });
    v8 = v3;
    v11 = v8.data[63];
    v12 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 8);
    v8.data[63] = v12;
    v14 = mk_fn63(&(v5), &(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(64) });
    for (size_t i = 0; i < 63; ++i) {
        v15.data[i] = UINT64_C(0);
    }
    v17 = mk_fn63(&(v5), &(mk_slice_uint8_t){ .data = v15.data, .len = UINT64_C(63) });
    return (mk_unit){0};
}
static __attribute__((unused)) void mk_library_inventory(void) {
    (void)&mk_fn5;
    (void)&mk_fn6;
    (void)&mk_fn7;
    (void)&mk_fn8;
    (void)&mk_fn9;
    (void)&mk_fn10;
    (void)&mk_fn11;
    (void)&mk_fn12;
    (void)&mk_fn13;
    (void)&mk_fn14;
    (void)&mk_fn15;
    (void)&mk_fn16;
    (void)&mk_fn17;
    (void)&mk_fn18;
    (void)&mk_fn19;
    (void)&mk_fn20;
    (void)&mk_fn21;
    (void)&mk_fn22;
    (void)&mk_fn23;
    (void)&mk_fn24;
    (void)&mk_fn25;
    (void)&mk_fn26;
    (void)&mk_fn27;
    (void)&mk_fn28;
    (void)&mk_fn29;
    (void)&mk_fn30;
    (void)&mk_fn31;
    (void)&mk_fn32;
    (void)&mk_fn33;
    (void)&mk_fn34;
    (void)&mk_fn35;
    (void)&mk_fn36;
    (void)&mk_fn37;
    (void)&mk_fn38;
    (void)&mk_fn39;
    (void)&mk_fn40;
    (void)&mk_fn41;
    (void)&mk_fn42;
    (void)&mk_fn43;
    (void)&mk_fn44;
    (void)&mk_fn45;
    (void)&mk_fn46;
    (void)&mk_fn47;
    (void)&mk_fn48;
    (void)&mk_fn49;
    (void)&mk_fn50;
    (void)&mk_fn51;
    (void)&mk_fn52;
    (void)&mk_fn53;
    (void)&mk_fn54;
    (void)&mk_fn55;
    (void)&mk_fn56;
    (void)&mk_fn57;
    (void)&mk_fn58;
    (void)&mk_fn59;
    (void)&mk_fn60;
    (void)&mk_fn61;
    (void)&mk_fn62;
    (void)&mk_fn63;
    (void)&mk_fn64;
    (void)&mk_fn65;
}
__attribute__((visibility("default"))) mk_s4 makoto_4hmac_4hmac_new(const mk_slice_uint8_t *v0) {
    return mk_fn42((mk_slice_uint8_t *)v0);
}
__attribute__((visibility("default"))) mk_unit makoto_4hmac_4hmac_update(mk_s4 *v0, const mk_slice_uint8_t *v1) {
    return mk_fn43(v0, (mk_slice_uint8_t *)v1);
}
__attribute__((visibility("default"))) mk_a32_uint8_t makoto_4hmac_4hmac_finalize(const mk_s4 *v0) {
    return mk_fn44((mk_s4 *)v0);
}
__attribute__((visibility("default"))) mk_a32_uint8_t makoto_4hmac_4hmac_authenticate(const mk_slice_uint8_t *v0, const mk_slice_uint8_t *v1) {
    return mk_fn45((mk_slice_uint8_t *)v0, (mk_slice_uint8_t *)v1);
}
__attribute__((visibility("default"))) uint8_t makoto_4hmac_4hmac_verify(const mk_s4 *v0, const mk_slice_uint8_t *v1) {
    return mk_fn46((mk_s4 *)v0, (mk_slice_uint8_t *)v1);
}
__attribute__((visibility("default"))) uint8_t makoto_4hmac_4hmac_tags_equal(const mk_slice_uint8_t *v0, const mk_slice_uint8_t *v1) {
    return mk_fn47((mk_slice_uint8_t *)v0, (mk_slice_uint8_t *)v1);
}
__attribute__((visibility("default"))) mk_s5 makoto_4hmac_9hmac_sha1_new(const mk_slice_uint8_t *v0) {
    return mk_fn52((mk_slice_uint8_t *)v0);
}
__attribute__((visibility("default"))) mk_unit makoto_4hmac_9hmac_sha1_update(mk_s5 *v0, const mk_slice_uint8_t *v1) {
    return mk_fn53(v0, (mk_slice_uint8_t *)v1);
}
__attribute__((visibility("default"))) mk_a20_uint8_t makoto_4hmac_9hmac_sha1_finalize(const mk_s5 *v0) {
    return mk_fn54((mk_s5 *)v0);
}
__attribute__((visibility("default"))) mk_a20_uint8_t makoto_4hmac_9hmac_sha1_authenticate(const mk_slice_uint8_t *v0, const mk_slice_uint8_t *v1) {
    return mk_fn55((mk_slice_uint8_t *)v0, (mk_slice_uint8_t *)v1);
}
__attribute__((visibility("default"))) uint8_t makoto_4hmac_9hmac_sha1_verify(const mk_s5 *v0, const mk_slice_uint8_t *v1) {
    return mk_fn56((mk_s5 *)v0, (mk_slice_uint8_t *)v1);
}
__attribute__((visibility("default"))) mk_s6 makoto_4hmac_11hmac_sha512_new(const mk_slice_uint8_t *v0) {
    return mk_fn59((mk_slice_uint8_t *)v0);
}
__attribute__((visibility("default"))) mk_unit makoto_4hmac_11hmac_sha512_update(mk_s6 *v0, const mk_slice_uint8_t *v1) {
    return mk_fn60(v0, (mk_slice_uint8_t *)v1);
}
__attribute__((visibility("default"))) mk_a64_uint8_t makoto_4hmac_11hmac_sha512_finalize(const mk_s6 *v0) {
    return mk_fn61((mk_s6 *)v0);
}
__attribute__((visibility("default"))) mk_a64_uint8_t makoto_4hmac_11hmac_sha512_authenticate(const mk_slice_uint8_t *v0, const mk_slice_uint8_t *v1) {
    return mk_fn62((mk_slice_uint8_t *)v0, (mk_slice_uint8_t *)v1);
}
__attribute__((visibility("default"))) uint8_t makoto_4hmac_11hmac_sha512_verify(const mk_s6 *v0, const mk_slice_uint8_t *v1) {
    return mk_fn63((mk_s6 *)v0, (mk_slice_uint8_t *)v1);
}
