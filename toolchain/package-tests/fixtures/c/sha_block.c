static uint32_t next_word(uint32_t *rng) {
    *rng = *rng * UINT32_C(1664525) + UINT32_C(1013904223);
    return *rng;
}
int main(void) {
#if !defined(MK_SHA256_TEST_PORTABLE) && defined(__APPLE__) && defined(__aarch64__) && defined(__ARM_FEATURE_SHA2)
    _Static_assert(mk_sha256_available, "the Apple SHA2 target must select the kernel");
#endif
    uint32_t rng = 0;
    for (unsigned sample = 0; sample < 256; ++sample) {
        mk_a8_uint32_t state;
        mk_a64_uint8_t block;
        for (unsigned i = 0; i < 8; ++i) state.data[i] = next_word(&rng);
        for (unsigned i = 0; i < 64; ++i) block.data[i] = (uint8_t)(next_word(&rng) >> 24);
        fn_compress(&state, &block);
        if (fwrite(state.data, sizeof(state.data), 1, stdout) != 1) return 1;
    }
    return 0;
}
