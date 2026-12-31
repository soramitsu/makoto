#include <stdio.h>
/* A case is two ranges, the length of the buffer, a flag for each function
   that has a result, and the bytes. The slice has exactly its own storage. */
int main(void) {
    uint64_t (*const f[4])(mk_slice_uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t) = {fn_order, fn_descending, fn_equal, fn_position};
    unsigned long long a, m, b, n, len;
    unsigned run[4];
    while (scanf("%llu %llu %llu %llu %llu %u %u %u %u", &a, &m, &b, &n, &len, &run[0], &run[1], &run[2], &run[3]) == 9) {
        mk_slice_uint8_t p = {calloc(len + !len, 1), len};
        for (uint64_t i = 0; i < len; i++) {
            unsigned byte;
            if (scanf("%u", &byte) != 1) return 3;
            p.data[i] = (uint8_t)byte;
        }
        for (int i = 0; i < 4; i++) {
            if (run[i]) printf(i ? " %llu" : "%llu", (unsigned long long)f[i](&p, a, m, b, n));
            else fputs(i ? " -" : "-", stdout);
        }
        puts("");
        free(p.data);
    }
    return 0;
}
