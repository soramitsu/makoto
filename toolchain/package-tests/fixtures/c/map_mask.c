int main(void) {
    const size_t lengths[] = {0, 1, 2, 4095, 4096, 4097, 65535};
    for (size_t t = 0; t < sizeof(lengths) / sizeof(lengths[0]); t++) {
        size_t n = lengths[t];
        uint32_t *p = malloc((n + 1) * sizeof(*p));
        if (!p) return 1;
        for (size_t i = 0; i <= n; i++) p[i] = (uint32_t)i;
        mk_slice_uint32_t d = {p, n};
        TRANSFORM(&d, 1, UINT32_C(0xaf436c59));
        for (size_t i = 0; i <= n; i++) {
            uint32_t mask = i > 0 && i < n ? UINT32_C(0xaf436c59) : 0;
            if (p[i] != ((uint32_t)i ^ mask)) return 2;
        }
        free(p);
    }
    return 0;
}
