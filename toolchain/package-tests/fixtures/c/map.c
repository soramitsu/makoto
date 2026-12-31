static uint16_t dest[10];
static void dump(void) {
    for (size_t i = 0; i < 10; i++) printf("%u ", (unsigned)dest[i]);
}
int main(int argc, char **argv) {
    (void)argc;
    uint16_t src[] = {65535, 4097, 2, 32769, 4, 5, 6, 7};
    for (size_t k = 0; k < 10; k++) dest[k] = (uint16_t)(k + 1);
    mk_slice_uint16_t d = {dest, 10}, s = {src, 8};
    size_t start = 1, end = 8, offset = 2;
    switch (argv[1][0]) {
    case 'd': d.len = 5; break;
    case 's': s.len = 4; break;
    case 'o': offset = SIZE_MAX - 1; start = 2; break;
    case 'e': start = 12; end = 11; break;
    case 'z': d.data = NULL; s.data = NULL; d.len = s.len = end = start = 0; break;
    case 'a': s.data = dest; break;
    case 'r': s.data = dest + 2; offset = 0; break;
    case 'i': s.data = dest; offset = 0; break;
    }
    if (atexit(dump) != 0) abort();
    printf("index=%llu ", (unsigned long long)TRANSFORM(&d, &s, offset, start, end, 65001));
    return 0;
}
