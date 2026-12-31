static uint32_t next(uint32_t *rng) {
    *rng = *rng * UINT32_C(1664525) + UINT32_C(1013904223);
    return *rng;
}
static void byte_reference(mk_a8_uint32_t *state, const mk_a16_uint32_t *words) {
    mk_a64_uint8_t bytes;
    for (unsigned i = 0; i < 16; ++i) {
        uint32_t w = words->data[i];
        for (unsigned j = 0; j < 4; ++j) bytes.data[4*i+j] = (uint8_t)(w >> (24-8*j));
    }
    fn_compress(state, &bytes);
}
int main(void) {
    uint32_t rng = 123;
    for (unsigned sample = 0; sample < 256; ++sample) {
        mk_a8_uint32_t a, b;
        mk_a16_uint32_t x, y;
        for (unsigned i = 0; i < 8; ++i) { a.data[i] = next(&rng); b.data[i] = next(&rng); }
        for (unsigned i = 0; i < 16; ++i) { x.data[i] = next(&rng); y.data[i] = next(&rng); }
        mk_a8_uint32_t expected_a = a, expected_b = b;
        mk_a16_uint32_t *second = sample % 2 ? &x : &y;
        byte_reference(&expected_a, &x);
        byte_reference(&expected_b, second);
        fn_together(&a, &x, &b, second);
        if (memcmp(&a, &expected_a, sizeof a) || memcmp(&b, &expected_b, sizeof b)) return 1;
        byte_reference(&expected_a, &x);
        byte_reference(&expected_a, &y);
        fn_together(&a, &x, &a, &y);
        if (memcmp(&a, &expected_a, sizeof a)) return 2;
    }
#if defined(__aarch64__) && defined(__ARM_FEATURE_SHA2) && !defined(MK_SHA256_TEST_PORTABLE)
    uint32_t area[32] = {0}, source[16] = {0}, state[8] = {0};
    if (mk_sha256_pair_words(area+5, source, state, area, 1)) return 3;
#endif
    return 0;
}
