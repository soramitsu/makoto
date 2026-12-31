int main(int argc, char **argv) {
    (void)argc;
    uint32_t a[] = {2,3,4}, b[] = {5,7,11,13};
    mk_slice_uint32_t x = {a, 3}, y = {b, 3};
    uint64_t start = 0;
    switch (argv[1][0]) {
        case 'l': y.len = 4; break;
        case 's': start = 1; break;
        case 'z': x.len = y.len = 0; x.data = y.data = NULL; break;
        case 'e': y.len = 0; y.data = NULL; start = UINT64_MAX; break;
        case 'b': y.len = 1; break;
    }
    return (int)CALL(&x, &y, start);
}
