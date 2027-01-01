int main(int argc, char **argv) {
    (void)argv;
    mk_a8_uint32_t out = {0};
    fn_copy(&out, 8);
    for (uint64_t i = 0; i < 8; i++) {
        uint32_t want = (uint32_t)(11 * (i + 1));
        if (out.data[i] != want || fn_first(i) != want ||
            fn_again(i) != want) return 1;
    }
    if (argc > 1 && fn_first(9) != 22) return 2;
    return 0;
}
