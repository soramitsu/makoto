int main(int argc, char **argv) {
    (void)argv;
    uint8_t small[] = {0, 1, 255};
    mk_slice_uint8_t tiny = {small, 3};
    if (argc > 1) return FIND(&tiny, 2, 37, 9) != 37;
    if (FIND(&tiny, 0, 37, 1) != 1) return 1;
    mk_slice_uint8_t empty = {NULL, 0};
    if (FIND(&empty, 0, 0, 0) != 0 || LINE(&empty, UINT64_MAX) != UINT64_MAX) return 2;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *buf = mmap(NULL, page * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buf == MAP_FAILED || mprotect(buf + page, page, PROT_READ | PROT_WRITE)) return 3;
    const uint8_t needles[] = {0, 1, 10, 127, 128, 254, 255};
    for (size_t n = 0; n <= 257; ++n) {
        // The last slice byte directly precedes an inaccessible page for every alignment.
        uint8_t *p = buf + page * 2 - n;
        mk_slice_uint8_t data = {p, n};
        for (size_t d = 0; d < sizeof needles; ++d) {
            uint8_t needle = needles[d];
            memset(p, needle ^ 1, n);
            for (size_t hit = 0; hit <= n; ++hit) {
                if (hit < n) p[hit] = needle;
                size_t starts[] = {0, 1, 7, 15, n, n + 1};
                for (size_t j = 0; j < sizeof starts / sizeof starts[0]; ++j) {
                    size_t start = starts[j];
                    size_t expected = start > n ? start : hit >= start ? hit : n;
                    if (FIND(&data, start, n, needle) != expected) return 4;
                    if (needle == 10 && LINE(&data, start) != expected + (expected < n)) return 5;
                }
                if (hit < n) p[hit] = needle ^ 1;
            }
        }
    }
    // Multiple matches across adjacent groups must return the earliest one in range.
    uint8_t *p = buf + page;
    mk_slice_uint8_t full = {p, page};
    memset(p, 7, page);
    p[31] = p[32] = p[64] = p[81] = p[page-1] = 10;
    if (FIND(&full, 33, 81, 10) != 64 || FIND(&full, 65, 81, 10) != 81 ||
        LINE(&full, 32) != 33 || LINE(&full, 82) != page) return 6;
    return munmap(buf, page * 3) != 0;
}
