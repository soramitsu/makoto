/* sha256.c provides a macro in portable builds, a function on ARM SHA2. */
#ifdef mk_sha256_pair_words
#define mk_sha256_pair_bytes(s0, b0, s1, b1, may_alias) 0
#else
static inline __attribute__((always_inline, unused)) int mk_sha256_pair_bytes(
        uint32_t state0[8], const uint8_t block0[64], uint32_t state1[8], const uint8_t block1[64],
        int may_alias) {
    /* Check before decoding. The first store can change the second input. */
    if (may_alias && (mk_sha256_overlap((uintptr_t)state0, 32, (uintptr_t)state1, 32) ||
                      mk_sha256_overlap((uintptr_t)state0, 32, (uintptr_t)block1, 64))) return 0;
    uint32_t left[16], right[16];
    __builtin_memcpy(left, block0, sizeof left);
    __builtin_memcpy(right, block1, sizeof right);
    for (unsigned i = 0; i < 16; ++i) {
        left[i] = __builtin_bswap32(left[i]);
        right[i] = __builtin_bswap32(right[i]);
    }
    return mk_sha256_pair_words(state0, left, state1, right, 0);
}
#endif
