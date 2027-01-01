int main(int argc, char **argv) {
    uint8_t bytes[] = {0xff, 0xf0, 0x90, 0x80, 0x80, 0x41, 0xff};
    mk_slice_uint8_t s = {bytes, sizeof bytes};
    if (argc != 2) return 1;
    if (argv[1][0] == 'b') return WALK(&s, 3, 8);
    if (argv[1][0] == 'o') return WALK(&s, 3, 2);
    if (!WALK(&s, 1, 6) || WALK(&s, 1, 4) || WALK(&s, 0, 1)) return 2;
    if (!WALK(&s, 7, 7) || !WALK(&s, 8, 8)) return 3;
    mk_slice_uint8_t empty = {NULL, 0};
    if (!WALK(&empty, 0, 0)) return 4;
    if (observed != 3 * mk_utf8_vector_available) return 5;
    return 0;
}
