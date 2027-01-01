static uint32_t state[140];
static void prefix(void) {
    unsigned first = 0;
    while (first < 140 && state[first] == 0) ++first;
    for (unsigned i = first; i < 140; ++i) if (state[i] != 0xa5a5a5a5) _Exit(9);
    printf("%u %u", first, calls);
}
int main(int argc, char **argv) {
    (void)argv;
    if (argc > 1) {
        mk_slice_uint32_t view = {state, 140};
        atexit(prefix);
        fn_fill32(&view, 2, 142, UINT32_C(0xa5a5a5a5));
        return 0;
    }

    {
        uint16_t data[320];
        mk_slice_uint16_t view = {data, 320}, empty = {NULL, 0};
        size_t threshold = 512 / sizeof(data[0]);
        size_t counts[] = {0, 1, threshold - 1, threshold, threshold + 1, 300};
        for (size_t k = 0; k < sizeof(counts)/sizeof(counts[0]); ++k) {
            size_t n = counts[k], start = 3;
            for (unsigned byte = 0; byte < 256; ++byte) {
                uint16_t uniform;
                memset(&uniform, byte, sizeof uniform);
                for (unsigned change = 0; change < 2; ++change) {
                    uint16_t value = uniform ^ change;
                    for (size_t i=0; i<320; ++i) data[i] = (uint16_t)i;
                    calls=0;
                    if (fn_fill16(&view, start, start+n, value) != start+n) return 1;
                    if (calls != (unsigned)(n >= threshold && !change)) return 2;
                    for (size_t i=0; i<320; ++i) {
                        if (data[i] != (i >= start && i < start+n ? value : (uint16_t)i)) return 3;
                    }
                }
            }
        }
        if (fn_fill16(&empty, SIZE_MAX, 0, 0) != SIZE_MAX) return 4;
    }

    {
        uint32_t data[320];
        mk_slice_uint32_t view = {data, 320}, empty = {NULL, 0};
        size_t threshold = 512 / sizeof(data[0]);
        size_t counts[] = {0, 1, threshold - 1, threshold, threshold + 1, 300};
        for (size_t k = 0; k < sizeof(counts)/sizeof(counts[0]); ++k) {
            size_t n = counts[k], start = 3;
            for (unsigned byte = 0; byte < 256; ++byte) {
                uint32_t uniform;
                memset(&uniform, byte, sizeof uniform);
                for (unsigned change = 0; change < 2; ++change) {
                    uint32_t value = uniform ^ change;
                    for (size_t i=0; i<320; ++i) data[i] = (uint32_t)i;
                    calls=0;
                    if (fn_fill32(&view, start, start+n, value) != start+n) return 1;
                    if (calls != (unsigned)(n >= threshold && !change)) return 2;
                    for (size_t i=0; i<320; ++i) {
                        if (data[i] != (i >= start && i < start+n ? value : (uint32_t)i)) return 3;
                    }
                }
            }
        }
        if (fn_fill32(&empty, SIZE_MAX, 0, 0) != SIZE_MAX) return 4;
    }

    {
        uint64_t data[320];
        mk_slice_uint64_t view = {data, 320}, empty = {NULL, 0};
        size_t threshold = 512 / sizeof(data[0]);
        size_t counts[] = {0, 1, threshold - 1, threshold, threshold + 1, 300};
        for (size_t k = 0; k < sizeof(counts)/sizeof(counts[0]); ++k) {
            size_t n = counts[k], start = 3;
            for (unsigned byte = 0; byte < 256; ++byte) {
                uint64_t uniform;
                memset(&uniform, byte, sizeof uniform);
                for (unsigned change = 0; change < 2; ++change) {
                    uint64_t value = uniform ^ change;
                    for (size_t i=0; i<320; ++i) data[i] = (uint64_t)i;
                    calls=0;
                    if (fn_fill64(&view, start, start+n, value) != start+n) return 1;
                    if (calls != (unsigned)(n >= threshold && !change)) return 2;
                    for (size_t i=0; i<320; ++i) {
                        if (data[i] != (i >= start && i < start+n ? value : (uint64_t)i)) return 3;
                    }
                }
            }
        }
        if (fn_fill64(&empty, SIZE_MAX, 0, 0) != SIZE_MAX) return 4;
    }
    return 0;
}
