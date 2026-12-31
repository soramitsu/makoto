/* The results and the written words of every shape, inside and outside the slices.
 * A run of the unit whose guarded loops are disabled must print the same. */
static uint64_t (*const shapes[])(mk_slice_uint32_t *, mk_slice_uint32_t *, mk_slice_uint32_t *, uint64_t, uint64_t) = { SHAPES };
static uint64_t state;
static uint64_t next(uint64_t n) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state % n;
}
static uint32_t *fill(uint64_t len, unsigned sorted) {
    uint32_t *data = calloc(len + 1, sizeof *data), last = 0;
    for (uint64_t i = 0; i < len; i++) {
        last = sorted ? last + (uint32_t)next(20) : (uint32_t)next(220);
        data[i] = next(30) ? last : (uint32_t)(7 + 2 * next(2));
    }
    return data;
}
int main(void) {
    for (size_t shape = 0; shape < sizeof shapes / sizeof *shapes; shape++) {
        state = 88172645463325252u;
        uint64_t hash = 1469598103934665603u;
        for (unsigned round = 0; round < 60000; round++) {
            const uint64_t lens[] = {next(90), next(40), next(40)};
            uint32_t *data[3];
            for (int i = 0; i < 3; i++) data[i] = fill(lens[i], round % 3);
            mk_slice_uint32_t out = {data[0], lens[0]}, x = {data[1], lens[1]}, y = {data[2], lens[2]};
            uint64_t a = round % 2 ? 0 : next(12), n = round % 4 ? next(lens[0] + 1) : lens[0];
            switch (round % 16) {
                case 1: n = lens[0] + next(5); break;
                case 2: a = UINT64_MAX - next(30); break;
                case 3: a = lens[0]; break;
                case 4: a = lens[0] - x.len; break;
                case 5: a = lens[0] - n; break;
            }
            uint64_t steps = n > a ? n - a : 0;
            if (steps < 4096) hash = (hash ^ shapes[shape](&out, &x, &y, a, n)) * 1099511628211u;
            for (uint64_t i = 0; i < lens[0]; i++) hash = (hash ^ data[0][i]) * 1099511628211u;
            if (round % 97 == 0) printf("%u %llu\n", round, (unsigned long long)hash);
            for (int i = 0; i < 3; i++) free(data[i]);
        }
        printf("%zu %llu\n", shape, (unsigned long long)hash);
    }
    return 0;
}
