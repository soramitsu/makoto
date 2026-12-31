/* Every pair of lengths up to 70 and position of the difference. Nothing stays
 * allocated after a call, and the result does not depend on what the function owns.
 * RUNS lists, for each of 13 loops, a function for each of 10 owners, a helper, and
 * the function that passes the helper its own count. */
typedef uint64_t (*mk_case)(mk_slice_uint8_t *, mk_slice_uint8_t *, mk_slice_uint32_t *, mk_slice_uint32_t *, uint64_t, uint32_t, uint64_t);
static void *const runs[] = { RUNS };
int main(void) {
    enum { EXITS = 13, OWNERS = 11 };
    static uint8_t a[70], b[70];
    static uint32_t w[70], z[70];
    uint64_t results = 0;
    if (sizeof runs / sizeof *runs != EXITS * (OWNERS + 1)) return 2;
    for (uint64_t len = 0; len <= 70; ++len) for (uint64_t at = 0; at <= len; ++at) for (int up = 0; up < 2; ++up) {
        for (uint64_t i = 0; i < len; ++i) { a[i] = b[i] = 100; w[i] = z[i] = (uint32_t)(3 * i); }
        if (at < len) { a[at] = up ? 200 : 7; w[at] = up ? UINT32_C(4000000001) : (uint32_t)(3 * at + 1); }
        for (int beyond = 0; beyond < 2; ++beyond) {
            /* An end past the slice leaves the loop for its fallback. The first probe hits. */
            if (beyond && len < 2) continue;
            const uint64_t n = len + (uint64_t)beyond;
            const uint32_t key = beyond ? w[n / 2] : w[at < len ? at : 0] + (uint32_t)(at == len);
            for (int e = 0; e < EXITS; ++e) {
                uint64_t expected = 0;
                for (int o = 0; o < OWNERS; ++o) {
                    const long before = mk_live_blocks;
                    const uint64_t result = ((mk_case)runs[(OWNERS + 1) * e + (o < 10 ? o : 11)])(
                        &(mk_slice_uint8_t){a, len}, &(mk_slice_uint8_t){b, len},
                        &(mk_slice_uint32_t){w, len}, &(mk_slice_uint32_t){z, len}, n, key, len + 1);
                    if (!o) expected = result;
                    if (result != expected || mk_live_blocks != before) {
                        printf("exit %d, owner %d, length %d, difference %d: result %d, expected %d, %ld blocks kept\n",
                            e, o, (int)len, (int)at, (int)result, (int)expected, mk_live_blocks - before);
                        return 1;
                    }
                }
                results = results * UINT64_C(1099511628211) + expected;
            }
        }
    }
    printf("%llu\n", (unsigned long long)results);
    return 0;
}
