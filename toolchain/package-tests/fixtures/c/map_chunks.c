#ifdef __APPLE__
#define APPLE 1
#else
#define APPLE 0
#endif
static WORD sample(size_t i) { return (WORD)(i * UINT64_C(0xc2f0d4ce3205b760)); }
int main(void) {
    const size_t ops = THREE_INPUTS ? 35 : 33;
    const size_t threshold = 4 * ((131072 + ops - 1) / ops);
    // Exercise every scalar tail both before and after a full batch.
    const size_t large[] = {threshold - 1, threshold, threshold + 1, 65535};
    for (size_t k = 0; k < 18 + sizeof(large) / sizeof(large[0]); k++) {
        size_t n = k < 18 ? k : large[k - 18];
        WORD *in = malloc((n + 1) * sizeof(*in)), *out = calloc(n + 1, sizeof(*out));
        if (!in || !out) return 1;
        for (size_t i = 0; i <= n; i++) in[i] = sample(i);
        mk_slice_WORD source = {in, n}, dest = {out, n};
        dispatched = 0;
#if THREE_INPUTS
        for (size_t i = 0; i < n; i++) out[i] = (WORD)(17 * i + k);
        mk_slice_WORD other = {in + 1, n};
        TRANSFORM(&dest, &source, &other, 43);
#else
        TRANSFORM(&dest, &source, 43);
#endif
        if (dispatched != ((APPLE && SCHEDULE) && n >= threshold)) return 4;
        for (size_t i = 0; i < n; i++) {
            if (in[i] != sample(i)) return 5;
            uint64_t x = sample(i) ^ 43;
#if THREE_INPUTS
            x = (x + sample(i + 1)) ^ (17 * i + k);
#endif
            for (size_t step = 0; step < 4; step++) {
                x = (WORD)((x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9));
                x = (WORD)((x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb));
                x ^= x >> 31;
            }
            if (out[i] != x) return 2;
        }
        if (out[n] != 0 || in[n] != sample(n)) return 3;
        free(in); free(out);
    }
    return 0;
}
