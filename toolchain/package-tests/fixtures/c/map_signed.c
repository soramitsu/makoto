int main(int argc, char **argv) {
    (void)argc;
    WORD input[] = {0, 1, (WORD)(MAX / 2), (WORD)(MAX / 2 + 1), (WORD)(MAX - 1), MAX};
    WORD out[6] = {0};
    SLICE d = {out, 6}, s = {input, 6};
    uint32_t k = (uint32_t)strtoul(argv[1], NULL, 10);
    TRANSFORM(&d, &s, 0, 0, 6, k);
    for (size_t i = 0; i < 6; ++i) printf("%llu ", (unsigned long long)out[i]);
    return 0;
}
