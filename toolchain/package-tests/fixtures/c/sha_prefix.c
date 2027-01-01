static uint32_t random_word(uint32_t *seed) {
    *seed = *seed * UINT32_C(1664525) + UINT32_C(1013904223);
    return *seed;
}
int main(void) {
    uint32_t seed = 8962;
    for (unsigned n = 16; n <= 64; ++n) {
        for (unsigned trial = 0; trial < 16; ++trial) {
            mk_a8_uint32_t initial;
            mk_a64_uint32_t input;
            for (unsigned i = 0; i < 8; ++i) initial.data[i] = random_word(&seed);
            for (unsigned i = 0; i < 64; ++i) input.data[i] = random_word(&seed);
            mk_a64_uint32_t schedule = input;
            mk_a8_uint32_t v = fn_compress_prefix(&initial, &schedule, n);
            for (unsigned i = 0; i < 64; ++i) {
                if ((i < 16 || i >= n) && schedule.data[i] != input.data[i]) return 1;
            }
            if (n == 64) {
                mk_a16_uint32_t words;
                memcpy(words.data, input.data, sizeof words);
                mk_a8_uint32_t digest = initial;
                fn_compress_words(&digest, &words);
                for (unsigned i = 0; i < 8; ++i)
                    if (initial.data[i] + v.data[i] != digest.data[i]) return 2;
            }
            if (mk_sha256_available) {
                uint32_t scratch[8];
                (void)scratch; // The portable macro ignores its arguments.
                mk_a64_uint32_t before = input;
                if (mk_sha256_try_prefix(input.data + 16, input.data, n, scratch)) return 3;
                if (memcmp(&input, &before, sizeof input)) return 4;
                if (mk_sha256_try_prefix(initial.data, input.data, n, scratch) != (n % 4 == 0)) return 5;
                if (n % 4 && memcmp(&input, &before, sizeof input)) return 6;
            }
            if (!fwrite(&v, sizeof v, 1, stdout) || !fwrite(&schedule, sizeof schedule, 1, stdout)) return 7;
        }
    }
    return 0;
}
