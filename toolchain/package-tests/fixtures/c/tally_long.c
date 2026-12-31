int main(void) {
    static uint16_t values[2 * UINT16_MAX + 3];
    mk_slice_uint16_t data = {values, sizeof values / sizeof *values};
    const unsigned limits[] = {65534, 65535, 65536, 131070, 131071, 131072};
    for (unsigned k = 0; k < sizeof limits / sizeof *limits; ++k) {
        unsigned end = limits[k];
        if (TALLY(&data, 0, end, 0, 7) != 7 + end) return 1;
        if (TALLY(&data, 1, end + 1, UINT16_MAX, 7) != 7) return 2;
    }
    values[65534] = values[65535] = values[131070] = UINT16_MAX;
    return TALLY(&data, 0, data.len, UINT16_MAX, 7) != 10;
}
