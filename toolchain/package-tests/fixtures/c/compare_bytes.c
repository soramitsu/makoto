int main(int argc, char **argv) {
    uint8_t storage[320] = {0}, other[260] = {0};
    mk_slice_uint8_t a = {storage, sizeof storage}, b = {other, sizeof other};
    if (argc > 1) {
        a.len = 3;
        // Early return on the first byte precedes a later invalid index.
        storage[0] = 1;
        if (CALL(&a, &b, (mk_s0){0}, 0, 32) != 777) return 1;
        storage[0] = 0;
        if (argv[1][0] == 'o')
            return CALL(&a, &b, (mk_s0){UINT64_MAX}, 1, 3) != 3;
        return CALL(&a, &b, (mk_s0){0}, 0, 32) != 32;
    }
    mk_slice_uint8_t empty = {NULL, 0};
    if (CALL(&empty, &empty, (mk_s0){UINT64_MAX}, 9, 8) != 9) return 2;
    for (size_t n = 1; n <= 257; n++) {
        for (size_t off = 0; off <= 2; off++) {
            a.len = n + off; b.len = n;
            for (size_t hit = 0; hit <= n; hit++) {
                if (hit < n) other[hit] = 1;
                const size_t starts[] = {0, 1, 7, 17, n};
                for (size_t j = 0; j < sizeof starts/sizeof starts[0]; ++j) {
                    size_t i = starts[j], expected = i > n ? i : (hit < n && hit >= i ? 777 : n);
                    if (CALL(&a, &b, (mk_s0){off}, i, n) != expected) return 3;
                }
                if (hit < n) other[hit] = 0;
            }
        }
    }
    return 0;
}
