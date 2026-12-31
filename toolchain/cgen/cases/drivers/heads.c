/* A skip never passes the exact end of a limit. The twenty heads test `i` and
 * `n`, with and without `k`, in both 64-bit types, first with checked and then
 * with wrapping arithmetic. A unit without its skips must print the same. */
static uint64_t (*const heads[])(mk_slice_uint8_t *, mk_slice_uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t *, mk_s0 *) = { HEADS };
static uint64_t state = 88172645463325252u;
static uint64_t next(uint64_t n) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state % n;
}
int main(void) {
    static const uint64_t near[] = {0, 1, 2, 3, 5, 7, 8, 20, 39, 40, 41, 100, 127, 128, 129, 255, 256, 257, 65535, 65536,
        UINT64_C(1) << 31, UINT64_C(1) << 32, (UINT64_C(1) << 32) + 7, UINT64_C(1) << 63, (UINT64_C(1) << 63) + 3,
        UINT64_MAX - 20, UINT64_MAX - 1, UINT64_MAX};
    enum { NEAR = sizeof near / sizeof *near };
    static uint8_t a[40], b[40];
    mk_slice_uint8_t x = {a, 40}, y = {b, 40};
    uint64_t r = 0;
    mk_s0 q = {0};
    for (size_t head = 0; head < sizeof heads / sizeof *heads; head++) {
        const unsigned form = head % 5;
        const int checked = head / 5 % 2 == 0;
        uint64_t hash = 1469598103934665603u, long_runs = 0;
        for (unsigned round = 0; round < 6000; round++) {
            const uint64_t start = next(41), n = near[next(NEAR)], k = near[next(NEAR)];
            // No proof admits these calls: the sum or the difference would fault.
            if (checked && form == 2 && n < k) continue;
            if (checked && form != 0 && form != 2 && k > UINT64_MAX - 41) continue;
            const uint64_t end = heads[head](&x, &y, start, n, k, &r, &q);
            long_runs += end - start >= 8 && end >= start;
            hash = (hash ^ end) * 1099511628211u;
        }
        printf("%zu %llu\n", head, (unsigned long long)hash);
        if (long_runs < 100) return 1;
    }
    return 0;
}
