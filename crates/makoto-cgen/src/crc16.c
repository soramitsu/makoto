/* CRC-16/IBM-3740 (CCITT-FALSE). Each table row contains the image of a
 * byte followed by another zero, one, two or three bytes. Polynomial
 * remainders are linear over XOR, so eight basis images define each row. */
#define MK_CCITT_B1(s,a) s, (s ^ a)
#define MK_CCITT_B2(s,a,b) MK_CCITT_B1(s,a), MK_CCITT_B1((s ^ b),a)
#define MK_CCITT_B3(s,a,b,c) MK_CCITT_B2(s,a,b), MK_CCITT_B2((s ^ c),a,b)
#define MK_CCITT_B4(s,a,b,c,d) MK_CCITT_B3(s,a,b,c), MK_CCITT_B3((s ^ d),a,b,c)
#define MK_CCITT_B5(s,a,b,c,d,e) MK_CCITT_B4(s,a,b,c,d), MK_CCITT_B4((s ^ e),a,b,c,d)
#define MK_CCITT_B6(s,a,b,c,d,e,f) MK_CCITT_B5(s,a,b,c,d,e), MK_CCITT_B5((s ^ f),a,b,c,d,e)
#define MK_CCITT_B7(s,a,b,c,d,e,f,g) MK_CCITT_B6(s,a,b,c,d,e,f), MK_CCITT_B6((s ^ g),a,b,c,d,e,f)
#define MK_CCITT_ROW(a,b,c,d,e,f,g,h) {MK_CCITT_B7(0,a,b,c,d,e,f,g), MK_CCITT_B7(h,a,b,c,d,e,f,g)}
static const uint16_t mk_ccitt_table[4][256] = {
    MK_CCITT_ROW(0x1021,0x2042,0x4084,0x8108,0x1231,0x2462,0x48c4,0x9188),
    MK_CCITT_ROW(0x3331,0x6662,0xccc4,0x89a9,0x0373,0x06e6,0x0dcc,0x1b98),
    MK_CCITT_ROW(0x3730,0x6e60,0xdcc0,0xa9a1,0x4363,0x86c6,0x1dad,0x3b5a),
    MK_CCITT_ROW(0x76b4,0xed68,0xcaf1,0x85c3,0x1ba7,0x374e,0x6e9c,0xdd38)
};

static inline uint16_t mk_ccitt_bytes(uint16_t state, const uint8_t *data, size_t len) {
    while (len >= 4) {
        state = mk_ccitt_table[3][(state >> 8) ^ data[0]]
              ^ mk_ccitt_table[2][(uint8_t)state ^ data[1]]
              ^ mk_ccitt_table[1][data[2]] ^ mk_ccitt_table[0][data[3]];
        data += 4;
        len -= 4;
    }
    while (len != 0) {
        state = (uint16_t)((uint32_t)state << 8) ^ mk_ccitt_table[0][(state >> 8) ^ *data++];
        --len;
    }
    return state;
}

#if !defined(MK_CCITT_TEST_PORTABLE) && defined(__clang__) && defined(__aarch64__) && defined(__ARM_FEATURE_AES) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#define MK_CCITT_HARDWARE 1
#define MK_CCITT_TARGET
typedef uint64_t mk_ccitt_block __attribute__((vector_size(16)));
static inline mk_ccitt_block mk_ccitt_fold(mk_ccitt_block v) {
    return (mk_ccitt_block)__builtin_neon_vmull_p64(v[0], 0xaefc)
         ^ (mk_ccitt_block)__builtin_neon_vmull_p64(v[1], 0x650b);
}
#elif !defined(MK_CCITT_TEST_PORTABLE) && (defined(__clang__) || defined(__GNUC__)) && defined(__x86_64__)
#define MK_CCITT_HARDWARE 1
#define MK_CCITT_TARGET __attribute__((target("pclmul")))
typedef uint64_t mk_ccitt_block __attribute__((vector_size(16)));
typedef long long mk_ccitt_words __attribute__((vector_size(16)));
static inline MK_CCITT_TARGET mk_ccitt_block mk_ccitt_fold(mk_ccitt_block v) {
    const mk_ccitt_words powers = {0xaefc, 0x650b};
    return (mk_ccitt_block)__builtin_ia32_pclmulqdq128((mk_ccitt_words)v, powers, 0x00)
         ^ (mk_ccitt_block)__builtin_ia32_pclmulqdq128((mk_ccitt_words)v, powers, 0x11);
}
#endif

#ifdef MK_CCITT_HARDWARE
/* Polynomial bit 0 is the low bit of the last wire byte. The byte reversal
 * is its own inverse on both supported little-endian hardware paths. */
static inline mk_ccitt_block mk_ccitt_reverse(mk_ccitt_block v) {
    return (mk_ccitt_block){__builtin_bswap64(v[1]), __builtin_bswap64(v[0])};
}
static inline mk_ccitt_block mk_ccitt_load(const uint8_t *data) {
    mk_ccitt_block native;
    __builtin_memcpy(&native, data, sizeof native);
    return mk_ccitt_reverse(native);
}

/* The two multipliers are x^128 and x^192 modulo x^16 + x^12 + x^5 + 1.
 * Folding preserves the polynomial remainder of the concatenated blocks. */
static inline MK_CCITT_TARGET uint16_t mk_ccitt_blocks(const uint8_t *data, size_t len) {
    mk_ccitt_block block = mk_ccitt_load(data);
    block[1] ^= UINT64_C(0xffff000000000000);
    data += 16;
    len -= 16;
    while (len >= 16) {
        block = mk_ccitt_fold(block) ^ mk_ccitt_load(data);
        data += 16;
        len -= 16;
    }
    mk_ccitt_block wire = mk_ccitt_reverse(block);
    uint8_t last[16];
    __builtin_memcpy(last, &wire, sizeof last);
    return mk_ccitt_bytes(mk_ccitt_bytes(0, last, sizeof last), data, len);
}
#endif

/* Differential builds retain the checked source for the same calls. */
#ifdef MK_CCITT_TEST_SOURCE
enum { mk_ccitt_available = 0 };
#else
enum { mk_ccitt_available = 1 };
#endif

static inline uint16_t mk_crc16_ccitt(const uint8_t *data, size_t len) {
#ifdef MK_CCITT_HARDWARE
    if (len >= 64) {
#if defined(__x86_64__) && !defined(__PCLMUL__)
        if (__builtin_cpu_supports("pclmul"))
#endif
            return mk_ccitt_blocks(data, len);
    }
#endif
    return mk_ccitt_bytes(UINT16_C(0xffff), data, len);
}
