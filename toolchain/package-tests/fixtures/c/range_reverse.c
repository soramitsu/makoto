int main(int argc, char **argv) {
    (void)argc;
    uint32_t a[] = {2,3,4}, b[] = {5,7,11,13};
    mk_slice_uint32_t x = {a, 3}, y = {b, 4};
    uint64_t start = 0, end = 3;
    switch (argv[1][0]) {
        case 'p': start = 1; end = 2; break;
        case 'z': x.data = y.data = NULL; x.len = y.len = end = 0; break;
        case 'e': x.data = y.data = NULL; x.len = y.len = 0; start = end = UINT64_MAX; break;
        case 's': start = 3; end = 2; break;
        case 'x': x.len = y.len = 2; break;
        case 'y': y.len = 2; break;
    }
    printf("%u\n", (unsigned)CALL(&x, &y, start, end));
    return 0;
}
