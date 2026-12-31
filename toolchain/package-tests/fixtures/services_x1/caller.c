/* A caller of the two libraries a-b and a_b. The declarations are written by
   hand from the ABI of language 0.1 (kotowari/05 section 11.9) and not taken
   from the emitted headers, which would hide a change of the ABI. */
#include <stdint.h>
#include <stdio.h>

struct triple { uint64_t a, b, c; };
struct bytes { uint8_t *data; uint64_t len; };
typedef struct triple select_fn(uint8_t *dst, uint8_t fallback, const struct bytes *src, struct triple value);
select_fn makoto_x3_612d62_1m_select;
select_fn makoto_3a_b_1m_select;

int main(void) {
    static const struct { const char *name; select_fn *select; } library[] = {
        { "a-b", makoto_x3_612d62_1m_select },
        { "a_b", makoto_3a_b_1m_select },
    };
    static const struct { uint64_t len; uint8_t expected; } row[] = { { 1, 97 }, { 0, 3 } };
    const struct triple value = { 1, UINT64_MAX, UINT64_C(1) << 63 };
    uint8_t input[1] = { 97 }, dst = 0;
    for (int l = 0; l < 2; l++) {
        for (int r = 0; r < 2; r++) {
            struct bytes src = { input, row[r].len };
            struct triple got = library[l].select(&dst, 3, &src, value);
            printf("%s: %llu bytes give %u and the value %llu %llu %llu\n", library[l].name,
                (unsigned long long)src.len, dst,
                (unsigned long long)got.a, (unsigned long long)got.b, (unsigned long long)got.c);
            if (dst != row[r].expected || got.a != value.a || got.b != value.b || got.c != value.c || input[0] != 97) return 1;
        }
    }
    return 0;
}
