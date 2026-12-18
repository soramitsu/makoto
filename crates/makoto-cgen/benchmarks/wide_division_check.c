/* Build with wide_division.py --check. Only the oracle may use wide / and %. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "current.c"

static mk_u128 next_word(void) {
    static mk_u128 x = UINT64_C(0x9990441a14aecf0f);
    x ^= x << 31;
    x ^= x >> 43;
    x ^= x << 37;
    return x;
}

static size_t cases;

static void check(mk_u128 a, mk_u128 b) {
    __int128 x = (__int128)a, y = (__int128)b;
    int overflow = a == ((mk_u128)1 << 127) && b == ~(mk_u128)0;
    mk_u128 q = b ? a / b : 0, r = b ? a % b : 0;
    /* Avoid evaluating the two fault cases in signed C arithmetic. */
    mk_u128 sq = overflow ? a : b ? (mk_u128)(x / y) : 0;
    mk_u128 sr = overflow || !b ? 0 : (mk_u128)(x % y);
    if (q != mk_w_div(a, b, 0) || r != mk_w_rem(a, b, 0) ||
        sq != mk_w_div(a, b, 1) || sr != mk_w_rem(a, b, 1)) {
        fprintf(stderr, "case %zu a %016" PRIx64 "%016" PRIx64 " b %016" PRIx64 "%016" PRIx64 "\n",
                cases, (uint64_t)(a >> 64), (uint64_t)a, (uint64_t)(b >> 64), (uint64_t)b);
        exit(1);
    }
    ++cases;
}

int main(void) {
    for (unsigned i = 0; i < 128; ++i)
        for (unsigned j = 0; j < 128; ++j)
            for (int a = -2; a <= 2; ++a)
                for (int b = -2; b <= 2; ++b)
                    check(((mk_u128)1 << i) + a, ((mk_u128)1 << j) + b);
    for (unsigned i = 0; i < (1U << 20); ++i) {
        mk_u128 a = next_word();
        mk_u128 b = next_word() >> (i % 128);
        check(a, b);
        check(a, -b);
        check(-a, b);
        check(-a, -b);
        check(a >> (i % 64), b);
    }
    printf("%zu pairs passed signed and unsigned division and remainder\n", cases);
}
