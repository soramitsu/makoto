/* CRC64-XZ, reflected polynomial 0xc96c5795d7870f42, init/xorout all ones.
 * Row j contains the remainder of byte i followed by j zero bytes. Each row
 * is linear in i, so its eight single-bit images specify all 256 entries.
 * Expand constants at C translation time; shared tables are immutable. */
#define MK_CRC64_1(s, a) (s), ((s) ^ (a))
#define MK_CRC64_2(s, a, b) MK_CRC64_1(s, a), MK_CRC64_1((s) ^ (b), a)
#define MK_CRC64_3(s, a, b, c) MK_CRC64_2(s, a, b), MK_CRC64_2((s) ^ (c), a, b)
#define MK_CRC64_4(s, a, b, c, d) MK_CRC64_3(s, a, b, c), MK_CRC64_3((s) ^ (d), a, b, c)
#define MK_CRC64_5(s, a, b, c, d, e) MK_CRC64_4(s, a, b, c, d), MK_CRC64_4((s) ^ (e), a, b, c, d)
#define MK_CRC64_6(s, a, b, c, d, e, f) MK_CRC64_5(s, a, b, c, d, e), MK_CRC64_5((s) ^ (f), a, b, c, d, e)
#define MK_CRC64_7(s, a, b, c, d, e, f, g) MK_CRC64_6(s, a, b, c, d, e, f), MK_CRC64_6((s) ^ (g), a, b, c, d, e, f)
#define MK_CRC64_ROW(a, b, c, d, e, f, g, h) MK_CRC64_7(0, a, b, c, d, e, f, g), MK_CRC64_7(h, a, b, c, d, e, f, g)

static const uint64_t mk_crc64_byte[256] = {
    MK_CRC64_ROW(
        UINT64_C(0xb32e4cbe03a75f6f), UINT64_C(0xf4843657a840a05b), UINT64_C(0x7bd0c384ff8f5e33), UINT64_C(0xf7a18709ff1ebc66),
        UINT64_C(0x7d9ba13851336649), UINT64_C(0xfb374270a266cc92), UINT64_C(0x64b62bcaebc387a1), UINT64_C(0xc96c5795d7870f42))
};

static inline uint64_t mk_crc64_tail(uint64_t state, const uint8_t *p, size_t n, uint8_t *dst) {
    for (size_t i = 0; i < n; ++i) {
        uint8_t byte = p[i];
        if (dst) dst[i] = byte;
        state = (state >> 8) ^ mk_crc64_byte[(uint8_t)(state ^ byte)];
    }
    return state;
}

/* Read exactly eight bytes even when the input is unaligned. */
static inline uint64_t mk_crc64_word(const uint8_t *p) {
    return (uint64_t)p[0] | (uint64_t)p[1] << 8 | (uint64_t)p[2] << 16 |
           (uint64_t)p[3] << 24 | (uint64_t)p[4] << 32 | (uint64_t)p[5] << 40 |
           (uint64_t)p[6] << 48 | (uint64_t)p[7] << 56;
}

/* The native recipe fixes its target to little-endian Apple arm64 (FEAT_PMULL).
 * On generic x86_64 the CPU feature test guards the PCLMUL variant.
 * The byte recurrence is independent of endianness. */
#if !defined(MK_CRC64_TEST_PORTABLE) && defined(__clang__) && defined(__aarch64__) && defined(__ARM_FEATURE_AES) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define MK_CRC64_FOLD 1
#define MK_CRC64_REQUIRED 1
#define MK_CRC64_TARGET
typedef uint64_t mk_crc64_block __attribute__((vector_size(16)));
static inline MK_CRC64_TARGET mk_crc64_block mk_crc64_mul_low(mk_crc64_block a, mk_crc64_block b) {
    return (mk_crc64_block)__builtin_neon_vmull_p64(a[0], b[0]);
}
static inline MK_CRC64_TARGET mk_crc64_block mk_crc64_mul_high(mk_crc64_block a, mk_crc64_block b) {
    return (mk_crc64_block)__builtin_neon_vmull_p64(a[1], b[1]);
}
#elif !defined(MK_CRC64_TEST_PORTABLE) && (defined(__GNUC__) || defined(__clang__)) && defined(__x86_64__)
#define MK_CRC64_FOLD 1
#ifdef __PCLMUL__
#define MK_CRC64_REQUIRED 1
#endif
#define MK_CRC64_TARGET __attribute__((target("pclmul")))
typedef uint64_t mk_crc64_block __attribute__((vector_size(16)));
typedef long long mk_crc64_x86_words __attribute__((vector_size(16)));
static inline MK_CRC64_TARGET mk_crc64_block mk_crc64_mul_low(mk_crc64_block a, mk_crc64_block b) {
    return (mk_crc64_block)__builtin_ia32_pclmulqdq128((mk_crc64_x86_words)a, (mk_crc64_x86_words)b, 0x00);
}
static inline MK_CRC64_TARGET mk_crc64_block mk_crc64_mul_high(mk_crc64_block a, mk_crc64_block b) {
    return (mk_crc64_block)__builtin_ia32_pclmulqdq128((mk_crc64_x86_words)a, (mk_crc64_x86_words)b, 0x11);
}
#endif

#ifdef MK_CRC64_FOLD
/* Copy the original wire bytes before folding if this reduction is fused
 * with a copy. Both hardware targets are little-endian and allow unaligned
 * input and output. The checksum-only call supplies a constant null dst. */
static inline mk_crc64_block mk_crc64_load(const uint8_t *p, uint8_t *dst, size_t offset) {
    mk_crc64_block block;
    __builtin_memcpy(&block, p + offset, sizeof(block));
    if (dst) __builtin_memcpy(dst + offset, &block, sizeof(block));
    return block;
}

static inline uint64_t mk_crc64_load_word(const uint8_t *p, uint8_t *dst) {
    uint64_t word = mk_crc64_word(p);
    if (dst) __builtin_memcpy(dst, &word, sizeof(word));
    return word;
}

/* Coefficients are the reflected powers of x modulo the ECMA polynomial.
 * Each pair advances a 128-bit lane by the indicated block distance. */
static inline MK_CRC64_TARGET mk_crc64_block mk_crc64_fold(mk_crc64_block a, mk_crc64_block k) {
    return mk_crc64_mul_low(a, k) ^ mk_crc64_mul_high(a, k);
}

/* The implicit high term of the polynomial contributes q to the high word. */
static inline MK_CRC64_TARGET uint64_t mk_crc64_reduce(mk_crc64_block value) {
    const mk_crc64_block reciprocal = {UINT64_C(0x9c3e466c172963d5), 0};
    const mk_crc64_block polynomial = {UINT64_C(0x92d8af2baf0e1e85), 0};
    mk_crc64_block q = mk_crc64_mul_low(value, reciprocal);
    return value[1] ^ q[0] ^ mk_crc64_mul_low(q, polynomial)[1];
}

#if defined(__aarch64__)
/* Stage eight disjoint input blocks before the first output store. Keeping
 * their original values in registers lets the same loads feed the checksum
 * and the copy even when source and destination have similar page offsets.
 * The signal fence constrains the compiler's ordering and emits no arm64
 * hardware fence. Read-only callers omit the store and the compiler fence. */
static inline MK_CRC64_TARGET __attribute__((always_inline)) void mk_crc64_fold8(
        mk_crc64_block lanes[8], mk_crc64_block stride, const uint8_t *p, uint8_t *dst) {
    mk_crc64_block words[8];
    __builtin_memcpy(words, p, sizeof words);
    if (dst) {
        __atomic_signal_fence(__ATOMIC_ACQ_REL);
        __builtin_memcpy(dst, words, sizeof words);
    }
    for (size_t i = 0; i < 8; ++i) lanes[i] = mk_crc64_fold(lanes[i], stride) ^ words[i];
}
#endif
static inline MK_CRC64_TARGET __attribute__((always_inline)) uint64_t mk_crc64_blocks(
        uint64_t state, const uint8_t *restrict p, size_t n, uint8_t *restrict dst) {
    /* The incoming register XORs into the low word before the first fold.
     * Store the original bytes even when the prefix supplies a nonzero state. */
    if (n < 16) {
        uint64_t head = mk_crc64_load_word(p, dst) ^ state;
        size_t extra = n - 8;
#if defined(__aarch64__)
        if (!extra) return mk_crc64_reduce((mk_crc64_block){head, 0});
        /* Right-align the seeded message in one lane using two in-bounds
         * unaligned reads. The overlap occupies the beginning of the last
         * word, where it receives the remaining high bits of the seed.
         * Both stores copy identical bytes to their shared positions. */
        unsigned bits = (unsigned)extra * 8;
        uint64_t tail = mk_crc64_load_word(p + extra, dst ? dst + extra : NULL) ^ (state >> bits);
        mk_crc64_block first = {head << (64 - bits), tail};
        const mk_crc64_block k127 = {UINT64_C(0xdabe95afc7875f40), 0};
        mk_crc64_block value = mk_crc64_mul_low(first, k127) ^ (mk_crc64_block){first[1], 0};
        return mk_crc64_reduce(value);
#else
        return mk_crc64_tail(mk_crc64_reduce((mk_crc64_block){head, 0}),
                             p + 8, extra, dst ? dst + 8 : NULL);
#endif
    }
    const mk_crc64_block step = {UINT64_C(0xe05dd497ca393ae4), UINT64_C(0xdabe95afc7875f40)};
    mk_crc64_block first = mk_crc64_load(p, dst, 0) ^ (mk_crc64_block){state, 0};

    /* With 8..15 bytes left over, consume them at the front. Shift the
     * seeded bytes to the high end of the lane so the leading zero bits
     * leave its remainder unchanged. The next full load may read and copy
     * the overlap again. Both accesses stay inside the disjoint ranges. */
    size_t head = 16;
    if (n % 16 >= 8) {
        head = n % 16;
        unsigned shift = (unsigned)(16 - head) * 8;
        first = shift == 64 ? (mk_crc64_block){0, first[0]} :
            (mk_crc64_block){first[0] << shift, (first[1] << shift) ^ (first[0] >> (64 - shift))};
    }
    p += head;
    if (dst) dst += head;
    n -= head;

    /* Eight independent chains hide the carry-less multiply latency. Fold
     * them back to one polynomial in their original stream order. */
    if (n >= 112) {
        mk_crc64_block lanes[8];
        lanes[0] = first;
        for (size_t i = 1; i < 8; ++i) lanes[i] = mk_crc64_load(p, dst, 16 * (i - 1));
        p += 112;
        if (dst) dst += 112;
        n -= 112;
        const mk_crc64_block stride = {UINT64_C(0x8757d71d4fcc1000), UINT64_C(0xd7d86b2af73de740)};
#if defined(__aarch64__)
        /* Arm64 has 32 vector registers. Keeping both halves of a 256-byte
         * group live leaves the polynomial multiplications independent. */
        if (n >= 128) {
            mk_crc64_block high[8];
            const mk_crc64_block stride16 = {UINT64_C(0x8260adf2381ad81c), UINT64_C(0xf31fd9271e228b79)};
            for (size_t i = 0; i < 8; ++i) high[i] = mk_crc64_load(p, dst, 16 * i);
            p += 128;
            if (dst) dst += 128;
            n -= 128;
            while (n >= 256) {
                mk_crc64_fold8(lanes, stride16, p, dst);
                mk_crc64_fold8(high, stride16, p + 128, dst ? dst + 128 : NULL);
                p += 256;
                if (dst) dst += 256;
                n -= 256;
            }
            for (size_t i = 0; i < 8; ++i) lanes[i] = mk_crc64_fold(lanes[i], stride) ^ high[i];
        }
#endif
        while (n >= 128) {
            for (size_t i = 0; i < 8; ++i) lanes[i] = mk_crc64_fold(lanes[i], stride) ^ mk_crc64_load(p, dst, 16 * i);
            p += 128;
            if (dst) dst += 128;
            n -= 128;
        }
#if defined(__aarch64__)
        /* Merge in stream order. Each halving can also absorb a complete
         * residual group without extending the scalar dependency chain. */
        const mk_crc64_block stride4 = {UINT64_C(0x6ae3efbb9dd441f3), UINT64_C(0x081f6054a7842df4)};
        for (size_t i = 0; i < 4; ++i) lanes[i] = mk_crc64_fold(lanes[i], stride4) ^ lanes[i + 4];
        if (n >= 64) {
            for (size_t i = 0; i < 4; ++i)
                lanes[i] = mk_crc64_fold(lanes[i], stride4) ^ mk_crc64_load(p, dst, 16 * i);
            p += 64;
            if (dst) dst += 64;
            n -= 64;
        }
        const mk_crc64_block stride2 = {UINT64_C(0x60095b008a9efa44), UINT64_C(0x3be653a30fe1af51)};
        for (size_t i = 0; i < 2; ++i) lanes[i] = mk_crc64_fold(lanes[i], stride2) ^ lanes[i + 2];
        if (n >= 32) {
            for (size_t i = 0; i < 2; ++i)
                lanes[i] = mk_crc64_fold(lanes[i], stride2) ^ mk_crc64_load(p, dst, 16 * i);
            p += 32;
            if (dst) dst += 32;
            n -= 32;
        }
        first = mk_crc64_fold(lanes[0], step) ^ lanes[1];
#else
        static const mk_crc64_block merge[7] = {
            {UINT64_C(0x9e735cb59b4724da), UINT64_C(0x947874de595052cb)},
            {UINT64_C(0x2fe3fd2920ce82ec), UINT64_C(0xe4ce2cd55fea0037)},
            {UINT64_C(0x2e30203212cac325), UINT64_C(0x0e31d519421a63a5)},
            {UINT64_C(0x6ae3efbb9dd441f3), UINT64_C(0x081f6054a7842df4)},
            {UINT64_C(0xb5ea1af9c013aca4), UINT64_C(0x69a35d91c3730254)},
            {UINT64_C(0x60095b008a9efa44), UINT64_C(0x3be653a30fe1af51)},
            {UINT64_C(0xe05dd497ca393ae4), UINT64_C(0xdabe95afc7875f40)}
        };
        first = lanes[7];
        for (size_t i = 0; i < 7; ++i) first ^= mk_crc64_fold(lanes[i], merge[i]);
#endif
    }
    while (n >= 16) {
        first = mk_crc64_fold(first, step) ^ mk_crc64_load(p, dst, 0);
        p += 16;
        if (dst) dst += 16;
        n -= 16;
    }

    const mk_crc64_block k127 = {UINT64_C(0xdabe95afc7875f40), 0};
    mk_crc64_block value = mk_crc64_mul_low(first, k127) ^ (mk_crc64_block){first[1], 0};
    return mk_crc64_tail(mk_crc64_reduce(value), p, n, dst);
}

/* Two entry points specialize the shared loop, including on generic x86 builds
 * where target-feature functions cannot inline into the dispatching caller. */
static inline MK_CRC64_TARGET uint64_t mk_crc64_read_blocks(uint64_t state, const uint8_t *p, size_t n) {
    return mk_crc64_blocks(state, p, n, NULL);
}

static inline MK_CRC64_TARGET __attribute__((nonnull(4))) uint64_t mk_crc64_copy_blocks(
        uint64_t state, const uint8_t *p, size_t n, uint8_t *dst) {
    return mk_crc64_blocks(state, p, n, dst);
}
#endif

#ifndef MK_CRC64_REQUIRED
static const uint64_t mk_crc64_slice[15][256] = {
    {MK_CRC64_ROW(
        UINT64_C(0x54e979925cd0f10d), UINT64_C(0xa9d2f324b9a1e21a), UINT64_C(0xc17d4962dc4ddab1), UINT64_C(0x10223dee1795abe7),
        UINT64_C(0x20447bdc2f2b57ce), UINT64_C(0x4088f7b85e56af9c), UINT64_C(0x8111ef70bcad5f38), UINT64_C(0x90fb71cad654a0f5))},
    {MK_CRC64_ROW(
        UINT64_C(0x3f0be14a916a6dcb), UINT64_C(0x7e17c29522d4db96), UINT64_C(0xfc2f852a45a9b72c), UINT64_C(0x6a87a57f245d70dd),
        UINT64_C(0xd50f4afe48bae1ba), UINT64_C(0x38c63ad73e7bddf1), UINT64_C(0x718c75ae7cf7bbe2), UINT64_C(0xe318eb5cf9ef77c4))},
    {MK_CRC64_ROW(
        UINT64_C(0x1dee8a5e222ca1dc), UINT64_C(0x3bdd14bc445943b8), UINT64_C(0x77ba297888b28770), UINT64_C(0xef7452f111650ee0),
        UINT64_C(0x4c300ac98dc40345), UINT64_C(0x986015931b88068a), UINT64_C(0xa218840d981e1391), UINT64_C(0xd6e9a7309f3239a7))},
    {MK_CRC64_ROW(
        UINT64_C(0x5c2d776033c4205e), UINT64_C(0xb85aeec0678840bc), UINT64_C(0xe26d72ab601e9ffd), UINT64_C(0x56024a7d6f33217f),
        UINT64_C(0xac0494fade6642fe), UINT64_C(0xcad186de13c29b79), UINT64_C(0x077ba297888b2877), UINT64_C(0x0ef7452f111650ee))},
    {MK_CRC64_ROW(
        UINT64_C(0x6184d55f721267c6), UINT64_C(0xc309aabee424cf8c), UINT64_C(0x14cbfa566747819d), UINT64_C(0x2997f4acce8f033a),
        UINT64_C(0x532fe9599d1e0674), UINT64_C(0xa65fd2b33a3c0ce8), UINT64_C(0xde670a4ddb760755), UINT64_C(0x2e16bbb019e2102f))},
    {MK_CRC64_ROW(
        UINT64_C(0x22ef0d5934f964ec), UINT64_C(0x45de1ab269f2c9d8), UINT64_C(0x8bbc3564d3e593b0), UINT64_C(0x85a0c5e208c539e5),
        UINT64_C(0x999924efbe846d4f), UINT64_C(0xa1eae6f4d206c41b), UINT64_C(0xd10d62c20b0396b3), UINT64_C(0x30c26aafb90933e3))},
    {MK_CRC64_ROW(
        UINT64_C(0xdabe95afc7875f40), UINT64_C(0x27a584742000a005), UINT64_C(0x4f4b08e84001400a), UINT64_C(0x9e9611d080028014),
        UINT64_C(0xaff48c8aaf0b1ead), UINT64_C(0xcd31b63ef11823df), UINT64_C(0x08bbc3564d3e593b), UINT64_C(0x117786ac9a7cb276))},
    {MK_CRC64_ROW(
        UINT64_C(0x646c955f440400fe), UINT64_C(0xc8d92abe880801fc), UINT64_C(0x036afa56bf1e1d7d), UINT64_C(0x06d5f4ad7e3c3afa),
        UINT64_C(0x0dabe95afc7875f4), UINT64_C(0x1b57d2b5f8f0ebe8), UINT64_C(0x36afa56bf1e1d7d0), UINT64_C(0x6d5f4ad7e3c3afa0))},
    {MK_CRC64_ROW(
        UINT64_C(0x53e7815838846436), UINT64_C(0xa7cf02b07108c86c), UINT64_C(0xdd46aa4b4d1f8e5d), UINT64_C(0x2855fbbd3531023f),
        UINT64_C(0x50abf77a6a62047e), UINT64_C(0xa157eef4d4c408fc), UINT64_C(0xd07772c206860f7d), UINT64_C(0x32364aafa202007f))},
    {MK_CRC64_ROW(
        UINT64_C(0x09abf11afca2d0d7), UINT64_C(0x1357e235f945a1ae), UINT64_C(0x26afc46bf28b435c), UINT64_C(0x4d5f88d7e51686b8),
        UINT64_C(0x9abf11afca2d0d70), UINT64_C(0xa7a68c743b540465), UINT64_C(0xdd95b7c3d9a6164f), UINT64_C(0x29f3c0ac1c42321b))},
    {MK_CRC64_ROW(
        UINT64_C(0xec32cffb23e3ed7d), UINT64_C(0x4abd30dde8c9c47f), UINT64_C(0x957a61bbd19388fe), UINT64_C(0xb82c6c5c0c290f79),
        UINT64_C(0xe2807793b75c0077), UINT64_C(0x57d8400cc1b61e6b), UINT64_C(0xafb08019836c3cd6), UINT64_C(0xcdb9af18a9d66729))},
    {MK_CRC64_ROW(
        UINT64_C(0xdda9f27ee08373ad), UINT64_C(0x298b4bd66e08f9df), UINT64_C(0x531697acdc11f3be), UINT64_C(0xa62d2f59b823e77c),
        UINT64_C(0xde82f198df49d07d), UINT64_C(0x2fdd4c1a119dbe7f), UINT64_C(0x5fba9834233b7cfe), UINT64_C(0xbf7530684676f9fc))},
    {MK_CRC64_ROW(
        UINT64_C(0x0dd9b4240837fd99), UINT64_C(0x1bb36848106ffb32), UINT64_C(0x3766d09020dff664), UINT64_C(0x6ecda12041bfecc8),
        UINT64_C(0xdd9b4240837fd990), UINT64_C(0x29ee2baaa9f1ada5), UINT64_C(0x53dc575553e35b4a), UINT64_C(0xa7b8aeaaa7c6b694))},
    {MK_CRC64_ROW(
        UINT64_C(0xf075e4ae5e05bdff), UINT64_C(0x723366771305657b), UINT64_C(0xe466ccee260acaf6), UINT64_C(0x5a1536f7e31b8b69),
        UINT64_C(0xb42a6defc63716d2), UINT64_C(0xfa8c74f423603321), UINT64_C(0x67c046c3e9ce78c7), UINT64_C(0xcf808d87d39cf18e))},
    {MK_CRC64_ROW(
        UINT64_C(0xe05dd497ca393ae4), UINT64_C(0x526306043b7c6b4d), UINT64_C(0xa4c60c0876f8d69a), UINT64_C(0xdb54b73b42ffb3b1),
        UINT64_C(0x2471c15d2af179e7), UINT64_C(0x48e382ba55e2f3ce), UINT64_C(0x91c70574abc5e79c), UINT64_C(0xb156a5c2f885d1bd))}
};

static inline uint64_t mk_crc64_step8(uint64_t word) {
    return mk_crc64_slice[6][(uint8_t)word] ^ mk_crc64_slice[5][(uint8_t)(word >> 8)] ^
           mk_crc64_slice[4][(uint8_t)(word >> 16)] ^ mk_crc64_slice[3][(uint8_t)(word >> 24)] ^
           mk_crc64_slice[2][(uint8_t)(word >> 32)] ^ mk_crc64_slice[1][(uint8_t)(word >> 40)] ^
           mk_crc64_slice[0][(uint8_t)(word >> 48)] ^ mk_crc64_byte[(uint8_t)(word >> 56)];
}

static inline uint64_t mk_crc64_portable(
        uint64_t state, const uint8_t *p, size_t n, uint8_t *dst) {
    /* A word advances the register by eight zero bytes after XORing the
     * little-endian input. Each of four interleaved lanes must advance by
     * four words between its inputs. The braid rows encode that 32-byte
     * advance on each source byte of a word. Reserve the final group for
     * four ordinary eight-byte updates to restore stream order. */
    static const uint64_t braid[8][256] = {
        {MK_CRC64_ROW(
            UINT64_C(0x60095b008a9efa44), UINT64_C(0xc012b601153df488), UINT64_C(0x12fdc3298575f795), UINT64_C(0x25fb86530aebef2a),
            UINT64_C(0x4bf70ca615d7de54), UINT64_C(0x97ee194c2bafbca8), UINT64_C(0xbd049db3f85167d5), UINT64_C(0xe8d1944c5facd12f))},
        {MK_CRC64_ROW(
            UINT64_C(0x437b87b31057bcdb), UINT64_C(0x86f70f6620af79b6), UINT64_C(0x9f36b1e7ee50ede9), UINT64_C(0xacb5cce473afc557),
            UINT64_C(0xcbb336e34851942b), UINT64_C(0x05bec2ed3fad36d3), UINT64_C(0x0b7d85da7f5a6da6), UINT64_C(0x16fb0bb4feb4db4c))},
        {MK_CRC64_ROW(
            UINT64_C(0x2df61769fd69b698), UINT64_C(0x5bec2ed3fad36d30), UINT64_C(0xb7d85da7f5a6da60), UINT64_C(0xfd6814644443aa45),
            UINT64_C(0x680887e327894a0f), UINT64_C(0xd0110fc64f12941e), UINT64_C(0x32fab0a7312b36b9), UINT64_C(0x65f5614e62566d72))},
        {MK_CRC64_ROW(
            UINT64_C(0xcbeac29cc4acdae4), UINT64_C(0x050d2a122657ab4d), UINT64_C(0x0a1a54244caf569a), UINT64_C(0x1434a848995ead34),
            UINT64_C(0x2869509132bd5a68), UINT64_C(0x50d2a122657ab4d0), UINT64_C(0xa1a54244caf569a0), UINT64_C(0xd1922ba23ae4cdc5))},
        {MK_CRC64_ROW(
            UINT64_C(0x31fcf86fdac7850f), UINT64_C(0x63f9f0dfb58f0a1e), UINT64_C(0xc7f3e1bf6b1e143c), UINT64_C(0x1d3f6c55793236fd),
            UINT64_C(0x3a7ed8aaf2646dfa), UINT64_C(0x74fdb155e4c8dbf4), UINT64_C(0xe9fb62abc991b7e8), UINT64_C(0x412e6a7c3c2d7155))},
        {MK_CRC64_ROW(
            UINT64_C(0x825cd4f8785ae2aa), UINT64_C(0x966106db5fbbdbd1), UINT64_C(0xbe1aa29d1079a927), UINT64_C(0xeeedea118ffd4ccb),
            UINT64_C(0x4f037b08b0f48713), UINT64_C(0x9e06f61161e90e26), UINT64_C(0xaed543096cdc02c9), UINT64_C(0xcf72293976b61b17))},
        {MK_CRC64_ROW(
            UINT64_C(0x0c3cfd59426228ab), UINT64_C(0x1879fab284c45156), UINT64_C(0x30f3f5650988a2ac), UINT64_C(0x61e7eaca13114558),
            UINT64_C(0xc3cfd59426228ab0), UINT64_C(0x15470403e34b0be5), UINT64_C(0x2a8e0807c69617ca), UINT64_C(0x551c100f8d2c2f94))},
        {MK_CRC64_ROW(
            UINT64_C(0xaa38201f1a585f28), UINT64_C(0xc6a8ef159bbea0d5), UINT64_C(0x1f89710098735f2f), UINT64_C(0x3f12e20130e6be5e),
            UINT64_C(0x7e25c40261cd7cbc), UINT64_C(0xfc4b8804c39af978), UINT64_C(0x6a4fbf22283bec75), UINT64_C(0xd49f7e445077d8ea))}
    };
    if (n >= 128) {
        uint64_t lanes[4] = {state};
        while (n >= 64) {
            for (size_t j = 0; j < 4; ++j) {
                uint64_t word = mk_crc64_word(p + 8 * j) ^ lanes[j];
                lanes[j] = braid[0][(uint8_t)word] ^ braid[1][(uint8_t)(word >> 8)] ^
                           braid[2][(uint8_t)(word >> 16)] ^ braid[3][(uint8_t)(word >> 24)] ^
                           braid[4][(uint8_t)(word >> 32)] ^ braid[5][(uint8_t)(word >> 40)] ^
                           braid[6][(uint8_t)(word >> 48)] ^ braid[7][(uint8_t)(word >> 56)];
            }
            if (dst) { __builtin_memcpy(dst, p, 32); dst += 32; }
            p += 32;
            n -= 32;
        }
        state = 0;
        for (size_t j = 0; j < 4; ++j) {
            uint64_t word = state ^ lanes[j] ^ mk_crc64_word(p + 8 * j);
            state = mk_crc64_step8(word);
        }
        if (dst) { __builtin_memcpy(dst, p, 32); dst += 32; }
        p += 32;
        n -= 32;
    }
    while (n >= 16) {
        uint64_t head = mk_crc64_word(p) ^ state;
        state = mk_crc64_slice[14][(uint8_t)head] ^ mk_crc64_slice[13][(uint8_t)(head >> 8)] ^
                mk_crc64_slice[12][(uint8_t)(head >> 16)] ^ mk_crc64_slice[11][(uint8_t)(head >> 24)] ^
                mk_crc64_slice[10][(uint8_t)(head >> 32)] ^ mk_crc64_slice[9][(uint8_t)(head >> 40)] ^
                mk_crc64_slice[8][(uint8_t)(head >> 48)] ^ mk_crc64_slice[7][(uint8_t)(head >> 56)] ^
                mk_crc64_slice[6][p[8]] ^ mk_crc64_slice[5][p[9]] ^ mk_crc64_slice[4][p[10]] ^ mk_crc64_slice[3][p[11]] ^
                mk_crc64_slice[2][p[12]] ^ mk_crc64_slice[1][p[13]] ^ mk_crc64_slice[0][p[14]] ^ mk_crc64_byte[p[15]];
        if (dst) { __builtin_memcpy(dst, p, 16); dst += 16; }
        p += 16;
        n -= 16;
    }
    if (n >= 8) {
        uint64_t word = mk_crc64_word(p) ^ state;
        state = mk_crc64_step8(word);
        if (dst) { __builtin_memcpy(dst, p, 8); dst += 8; }
        p += 8;
        n -= 8;
    }
    return mk_crc64_tail(state, p, n, dst);
}
#endif

/* A nonnull destination has len writable bytes disjoint from the source.
 * With len zero neither pointer is dereferenced or used for address arithmetic. */
static inline uint64_t mk_crc64_update(
        uint64_t state, const uint8_t *data, size_t len, uint8_t *dst) {
#ifdef MK_CRC64_FOLD
    if (len >= 8
#ifndef MK_CRC64_REQUIRED
        && __builtin_cpu_supports("pclmul")
#endif
    ) {
        return dst ? mk_crc64_copy_blocks(state, data, len, dst) : mk_crc64_read_blocks(state, data, len);
    }
#endif
#ifdef MK_CRC64_REQUIRED
    return mk_crc64_tail(state, data, len, dst);
#else
    return mk_crc64_portable(state, data, len, dst);
#endif
}

/* Continue from the prefix register without finalizing between segments.
 * The prefix is consumed before the first store. For nonzero len the caller
 * provides disjoint readable src and writable dst ranges of exactly len bytes. */
static inline uint64_t mk_crc64_prefix_copy(
        const uint8_t *prefix, size_t prefix_len, const uint8_t *src, size_t len, uint8_t *dst) {
    uint64_t state = mk_crc64_update(UINT64_MAX, prefix, prefix_len, NULL);
    return ~mk_crc64_update(state, src, len, dst);
}

static inline uint64_t mk_crc64_xz_copy(uint8_t *dst, const uint8_t *data, size_t len) {
    return ~mk_crc64_update(UINT64_MAX, data, len, dst);
}

/* The result points to a separate local. An overlapping stream must replay
 * its original ordered loop without having modified the destination or sum. */
static inline int mk_crc64_try_copy(uint8_t *dst, const uint8_t *src, size_t len, uint64_t *sum) {
    if (len) {
        if (!dst || !src) return 0;
        uintptr_t d = (uintptr_t)dst, s = (uintptr_t)src;
        if ((d >= s ? d - s : s - d) < len) return 0;
    }
    *sum = mk_crc64_xz_copy(dst, src, len);
    return 1;
}

static inline uint64_t mk_crc64_xz(const uint8_t *data, size_t len) {
    (void)&mk_crc64_try_copy;
    (void)&mk_crc64_prefix_copy;
    return mk_crc64_xz_copy(NULL, data, len);
}

#undef MK_CRC64_FOLD
#undef MK_CRC64_REQUIRED
#undef MK_CRC64_TARGET
#undef MK_CRC64_ROW
#undef MK_CRC64_7
#undef MK_CRC64_6
#undef MK_CRC64_5
#undef MK_CRC64_4
#undef MK_CRC64_3
#undef MK_CRC64_2
#undef MK_CRC64_1
