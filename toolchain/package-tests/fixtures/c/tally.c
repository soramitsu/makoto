int main(int argc, char **argv) {
    WORD bytes[265] = {0};
    SLICE d = {bytes, 265};
    if (argc > 1) {
        unsigned seed = 255;
        d.len = 1;
        bytes[0] = argv[1][0] == 'o' ? 99 : 0;
        uint8_t n = TALLY(&d, 0, 20, 99, seed);
        return n != (uint8_t)(seed + 20 * (bytes[0] == 99));
    }
    for (unsigned n = 0; n <= 145; ++n) {
        for (unsigned style = 0; style < 5; ++style) {
            unsigned start = n % 5, seed = 7;
            unsigned current = seed;
            for (unsigned i = 0; i < n; ++i) {
                int hit = style == 0 || (style == 1 && i < 15) || (style == 2 && i == 33) || (style == 3 && i % 3 == 0);
                bytes[1+i] = hit ? 99 : 223;
                if (i >= start && (bytes[1+i] CMP 99)) ++current;
            }
            SLICE part = {bytes+1, n};
            uint8_t actual = TALLY(&part, start, n, 99, seed);
            uint8_t expected = (uint8_t)current;
            if (actual != expected) return 1;
        }
    }
    return 0;
}
