int main(int argc, char **argv) {
    (void)argc;
    uint8_t data[] = {1, 2, 3, 4};
    mk_slice_uint8_t input = {data, 4};
    switch (argv[1][0]) {
        case 'v': return CALL(&input, 1, 3, 0) != 31;
        case 'z': return CALL(&input, UINT64_MAX, 1, 1) != 0;
        case 'b': return (int)CALL(&input, 2, 3, 1);
        default: return (int)CALL(&input, UINT64_MAX, 2, 1);
    }
}
