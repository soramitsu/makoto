/* UTF-8 accepts exactly the encodings of Unicode scalar values. The scalar
 * path also handles short inputs, so small fields need no vector setup. */
static inline uint8_t mk_utf8_scalar(const uint8_t *data, size_t count) {
    while (count != 0) {
        uint8_t lead = *data++;
        --count;
        if (lead < 0x80) continue;
        if (lead < 0xc2 || lead > 0xf4) return 0;
        size_t tail = 1u + (lead >= 0xe0) + (lead >= 0xf0);
        if (count < tail) return 0;
        uint8_t second = *data;
        if ((lead == 0xe0 && second < 0xa0) || (lead == 0xed && second >= 0xa0) ||
            (lead == 0xf0 && second < 0x90) || (lead == 0xf4 && second >= 0x90))
            return 0;
        for (size_t i = 0; i < tail; ++i)
            if ((data[i] & 0xc0) != 0x80) return 0;
        data += tail;
        count -= tail;
    }
    return 1;
}

#if defined(__clang__) && (defined(__aarch64__) || defined(__x86_64__)) && !defined(MK_UTF8_TEST_PORTABLE)
enum { mk_utf8_vector_available = 1 };
typedef uint8_t mk_utf8_block __attribute__((vector_size(16)));

static inline mk_utf8_block mk_utf8_load(const uint8_t *src) {
    mk_utf8_block bytes;
    __builtin_memcpy(&bytes, src, sizeof(bytes));
    return bytes;
}

#if defined(__aarch64__)
/* AArch64 TBL selects one byte from a 16-entry vector. Each index is a nibble. */
static inline mk_utf8_block mk_utf8_lookup(mk_utf8_block table, mk_utf8_block index) {
    typedef signed char signed_block __attribute__((vector_size(16)));
    return (mk_utf8_block)__builtin_neon_vqtbl1q_v((signed_block)table, (signed_block)index, 48);
}
#endif

/* Each comparison below returns 0xff in matching byte lanes. Three predecessor
 * vectors keep a sequence spanning two registers subject to the same rules. */
static inline mk_utf8_block mk_utf8_errors(mk_utf8_block prev, mk_utf8_block b) {
    mk_utf8_block p1 = __builtin_shufflevector(prev,b,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30);
    mk_utf8_block p2 = __builtin_shufflevector(prev,b,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29);
    mk_utf8_block p3 = __builtin_shufflevector(prev,b,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28);
#if defined(__aarch64__)
    /* The intersection identifies an error in the adjacent pair (p1,b).
     * Bits 0 and 1 are missing and unexpected continuations. Bits 2..6 mark
     * overlong, surrogate and out-of-range encodings by their first two bytes.
     * Bit 7 is set for two adjacent continuations. Such a pair is required
     * exactly two positions after an E0..FF or three after an F0..FF. */
    const mk_utf8_block hi = {2,2,2,2,2,2,2,2,128,128,128,128,17,1,13,97};
    const mk_utf8_block lo = {183,147,131,131,195,227,227,227,227,227,227,227,227,235,227,227};
    const mk_utf8_block cur = {1,1,1,1,1,1,1,1,182,214,218,218,1,1,1,1};
    mk_utf8_block pair = mk_utf8_lookup(hi, p1 >> 4) & mk_utf8_lookup(lo, p1 & 15) & mk_utf8_lookup(cur, b >> 4);
    return pair ^ ((mk_utf8_block)((p2 >= 0xe0) | (p3 >= 0xf0)) & 128);
#else
    mk_utf8_block needs = (p1 >= 0xc0) | (p2 >= 0xe0) | (p3 >= 0xf0);
    mk_utf8_block continuation = (b & 0xc0) == 0x80;
    mk_utf8_block bad_lead = ((b & 0xfe) == 0xc0) | (b > 0xf4);
    mk_utf8_block bad_second = ((p1 == 0xe0) & (b < 0xa0)) | ((p1 == 0xed) & (b >= 0xa0)) |
                               ((p1 == 0xf0) & (b < 0x90)) | ((p1 == 0xf4) & (b >= 0x90));
    return (needs ^ continuation) | bad_lead | bad_second;
#endif
}

static inline uint8_t mk_utf8_valid(const uint8_t *data, size_t count) {
    /* The prefix starts on a scalar boundary. ASCII-only blocks leave the
     * next block on a scalar boundary and require no continuation checks. */
    while (count >= 64) {
        mk_utf8_block both = mk_utf8_load(data) | mk_utf8_load(data + 16) |
                             mk_utf8_load(data + 32) | mk_utf8_load(data + 48);
        if (__builtin_reduce_max(both) >= 0x80) break;
        data += 64;
        count -= 64;
    }
    if (count < 16) return mk_utf8_scalar(data, count);
    mk_utf8_block prev = {0}, errors = {0};
    while (count >= 16) {
        mk_utf8_block b = mk_utf8_load(data);
        errors |= mk_utf8_errors(prev, b);
        prev = b;
        data += 16;
        count -= 16;
    }
    /* The first padded ASCII byte detects a truncated scalar, including at
     * an exact block boundary. The partial load reads only live bytes. */
    mk_utf8_block tail = {0};
    if (count != 0) __builtin_memcpy(&tail, data, count);
    errors |= mk_utf8_errors(prev, tail);
    return __builtin_reduce_max(errors) == 0;
}
#else
enum { mk_utf8_vector_available = 0 };
static inline uint8_t mk_utf8_valid(const uint8_t *data, size_t count) {
    return mk_utf8_scalar(data, count);
}
#endif
