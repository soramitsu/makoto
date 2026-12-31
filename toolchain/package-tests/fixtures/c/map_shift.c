static uint16_t dest[3] = {7,7,7};
static void dump(void) {
    for (size_t i = 0; i < 3; ++i) printf("%u ", (unsigned)dest[i]);
}
int main(int argc, char **argv) {
    (void)argc;
    uint16_t in[] = {48,32,16};
    mk_slice_uint16_t d = {dest, 3}, s = {in, 3};
    uint32_t first = 1, second = 1;
    size_t end = 3;
    switch (argv[1][0]) {
    case 'm': first = 0; second = 15; break;
    case 'a': first = 16; break;
    case 'b': second = 16; break;
    case 'h': second = UINT32_MAX; break;
    case 'o': first = second = 16; break;
    case 's': s.len = 0; second = 16; break;
    case 'p': s.len = 1; break;
    case 'z': end = 0; d.data = s.data = NULL; first = second = 16; break;
    }
    if (atexit(dump) != 0) abort();
    (void)TRANSFORM(&d, &s, 0, 0, end, first, second);
    return 0;
}
