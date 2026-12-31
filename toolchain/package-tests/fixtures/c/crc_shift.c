static uint8_t out[20], expected[20];
static void observe(void) {
    if (memcmp(out, expected, sizeof out) || shifted != SHIFTED || fused != FUSED) abort();
}
int main(void) {
    uint8_t input[8] = {19, 98, 3, 244, 16, 17, 9, 63};
    for (size_t i = 0; i < sizeof out; ++i) expected[i] = out[i] = 50 + i;
    memcpy(expected + 4, input, sizeof input);
    if (12 + SHIFT <= 17) {
        memmove(expected + 1 + SHIFT, expected + 1, 11);
        if (PROBE < 17) expected[PROBE] ^= 63;
    }
    mk_slice_uint8_t src = {input, 8}, dst = {out, 17};
    if (atexit(observe)) abort();
    uint64_t crc = fn_encode(&dst, &src, SHIFT, PROBE);
    return crc != mk_crc64_xz(expected,12 + SHIFT);
}
