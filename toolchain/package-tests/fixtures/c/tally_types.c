int main(int argc, char **argv) {
    SAMPLE levels[] = {LOW, LOW + 1, HIGH / 2, HIGH - 1, HIGH, 0, 1};
    CARRIER storage[163];
    COLLECTION
    for (unsigned i = 0; i < 161; ++i)
        data.data[i] = (CARRIER)levels[i % 7];
    if (argc > 1) {
        /* A negative seed can also overflow after crossing zero inside a batch. */
        int seed = argv[1][0] == 'n' ? -1 : 126;
        uint8_t value = TALLY(&data, 0, 161, (CARRIER)LOW, (uint8_t)seed);
        return value != (uint8_t)(seed + 161);
    }
    const unsigned starts[] = {0, 1, 7, 16, 65, 161, 162};
    const unsigned lengths[] = {0, 1, 15, 16, 17, 63, 64, 65, 129, 161};
    for (unsigned a = 0; a < sizeof starts / sizeof *starts; ++a)
        for (unsigned b = 0; b < sizeof lengths / sizeof *lengths; ++b)
            for (unsigned t = 0; t < 7; ++t) {
                unsigned start = starts[a], end = lengths[b];
                int expected = -100;
                for (unsigned i = start; i < end; ++i)
                    expected += levels[i % 7] >= levels[t];
                uint8_t result = TALLY(&data, start, end, (CARRIER)levels[t], (uint8_t)-100);
                if (result != (uint8_t)expected) return 2;
            }
    return 0;
}
