static uint16_t out[4] = {0, 0, 0, 0};
static void dump(void) {
    for (size_t i = 0; i < 4; i++) printf("%u ", (unsigned)out[i]);
}
int main(int argc, char **argv) {
    (void)argc;
    uint16_t in[] = {9,65534,1,7};
    if (argv[1][0] == 'f') in[2] = 65535;
    mk_slice_uint16_t d = {out, 4}, s = {in, 4};
    if (atexit(dump) != 0) abort();
    TRANSFORM(&d,&s);
    return 0;
}
