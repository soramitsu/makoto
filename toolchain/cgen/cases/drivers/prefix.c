/* The results of every shape, inside and outside the slice. A run of the unit
 * whose skips are disabled must print the same. */
static uint64_t (*const shapes[])(mk_slice_uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t) = { SHAPES };
static uint64_t state;
static uint64_t next(uint64_t n) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state % n;
}
int main(void) {
    static const uint8_t bytes[] = {0, 1, 127, 128, 255};
    for (size_t shape = 0; shape < sizeof shapes / sizeof *shapes; shape++) {
        state = 88172645463325252u;
        uint64_t hash = 1469598103934665603u;
        for (unsigned round = 0; round < 60000; round++) {
            const uint64_t len = next(round % 8 ? 80 : 400);
            // An empty slice still has one readable byte, which the original loop loads
            // when a caller breaks its contract.
            uint8_t *data = calloc(len ? len : 1, 1);
            const unsigned change = round % 5 ? 64 : 3, half = (unsigned)next(len / 2 + 1);
            for (uint64_t i = 0; i < len; i++)
                data[i] = i >= half && half && next(change) ? data[i - half] : bytes[next(5)];
            mk_slice_uint8_t page = {data, len};
            uint64_t a = next(len + 1), b = round % 3 ? a + half : next(len + 1);
            uint64_t m = next(len - a + 1), n = round % 4 ? m : next(len + 1);
            if (b <= len && n > len - b) n = len - b;
            switch (round % 32) {
                case 1: a = len; break;
                case 2: b = len + next(3); break;
                case 3: a = UINT64_MAX - next(4); break;
                case 4: b = UINT64_MAX - next(40); break;
                case 5: m += next(9); n += next(9); break;
                case 6: b = a; break;
            }
            hash = (hash ^ shapes[shape](&page, a, m, b, n)) * 1099511628211u;
            if (round % 97 == 0) printf("%u %llu\n", round, (unsigned long long)hash);
            free(data);
        }
        printf("%zu %llu\n", shape, (unsigned long long)hash);
    }
    return 0;
}
