static uint16_t data[16];
static void dump(void) {
    for (size_t i = 0; i < 4; ++i) printf("%u ", (unsigned)data[i]);
}
int main(int argc, char **argv) {
    mk_slice_uint16_t s = {data, 16};
    if (argc > 1) {
        atexit(dump);
        TRANSFORM(&s, 0, 4, argv[1][0] == 'b' ? 14 : SIZE_MAX, 4);
        return 3;
    }
    for (size_t dst = 0; dst <= 8; ++dst)
    for (size_t a = 0; a <= 8; ++a)
    for (size_t b = 0; b <= 8; ++b)
    for (size_t n = 0; n <= 8; ++n) {
        uint16_t ref[16];
        for (size_t i = 0; i < 16; ++i) ref[i] = data[i] = (uint16_t)(65000 + 27*i);
        for (size_t i = 0; i < n; ++i)
            ref[dst+i] = (uint16_t)((ref[a+i] ^ 255) + ref[b+i]);
        chunks = 0;
        TRANSFORM(&s, dst, a, b, n);
        for (size_t i = 0; i < 16; ++i) if (data[i] != ref[i]) return 1;
        size_t da = dst > a ? dst-a : a-dst, db = dst > b ? dst-b : b-dst;
        if (chunks != (size_t)(n && (!da || da >= n) && (!db || db >= n))) return 2;
    }
    return 0;
}
