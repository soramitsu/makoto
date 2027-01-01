#include <stdio.h>
static unsigned long long number(void) {
    unsigned long long n;
    if (scanf("%llu", &n) != 1) exit(3);
    return n;
}
int main(void) {
    for (unsigned long long id; scanf("%llu", &id) == 1;) {
        if (id < COUNT) {
            mk_slice_uint8_t p = {NULL, number()};
            p.data = calloc(p.len + !p.len, 1);
            for (uint64_t i = 0; i < p.len; i++) p.data[i] = (uint8_t)number();
            uint64_t a = number(), m = number(), b = number(), n = number();
            uint64_t (*const f[])(mk_slice_uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t) = {BYTES};
            printf("%llu\n", (unsigned long long)f[id](&p, a, m, b, n));
            free(p.data);
        } else {
            mk_slice_uint32_t s[3];
            for (int k = 0; k < 3; k++) {
                s[k].len = number();
                s[k].data = calloc(s[k].len + !s[k].len, sizeof *s[k].data);
                for (uint64_t i = 0; i < s[k].len; i++) s[k].data[i] = (uint32_t)number();
            }
            uint32_t limit = (uint32_t)number();
            uint64_t (*const f[])(mk_slice_uint32_t *, mk_slice_uint32_t *, mk_slice_uint32_t *, uint32_t) = {WORDS};
            printf("%llu", (unsigned long long)f[id - COUNT](&s[0], &s[1], &s[2], limit));
            for (uint64_t i = 0; i < s[0].len; i++) printf(" %u", s[0].data[i]);
            puts("");
            for (int k = 0; k < 3; k++) free(s[k].data);
        }
    }
    return 0;
}
