static uint8_t a[] = {0,1,0}, b[] = {11,12,13,14};
static void observe(void) { printf("b=%u,%u,%u,%u\n", b[0], b[1], b[2], b[3]); }
int main(int argc, char **argv) {
    (void)argc;
    mk_slice_uint8_t x = {a,3}, y = {b,4};
    uint64_t offset = 1, end = 3;
    atexit(observe);
    switch (argv[1][0]) {
        case 'a': y.data = a; y.len = 3; x.data = a; offset = 0; break;
        case 'p': y.len = 1; break;
        case 'o': offset = UINT64_MAX; break;
        case 'm': offset = UINT64_MAX; a[1] = 0; break;
        case 'z': end = 0; x.data = y.data = NULL; x.len = y.len = 0; break;
    }
    printf("sum=%llu\n", (unsigned long long)CALL(&x,&y,end,offset));
    return 0;
}
