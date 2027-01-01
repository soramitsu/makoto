// Compare divide.h with the division of the compiler's own runtime.
// check.sh runs this. It does not link where that runtime has no division of
// 128 bits, which is where divide.h is used.
#include <stdint.h>
#include <stdio.h>
#define MAKOTO_TEST_DIVISION
#include "divide.h"

static uint64_t state = 88172645463325252u;
static uint64_t next(void) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

// Numbers of every length, runs of ones, and the neighbors of powers of two.
static wide pick(void) {
    unsigned kind = (unsigned)(next() % 6), shift = (unsigned)(next() % 128);
    wide any = (wide)next() << 64;
    any |= next();
    switch (kind) {
        case 0: return any;
        case 1: return any >> shift;
        case 2: return ~(wide)0 >> shift;
        case 3: return ~(wide)0 << shift;
        case 4: return (wide)1 << shift;
        default: return ((wide)1 << shift) + next() % 5 - 2;
    }
}

int main(void) {
    unsigned long pairs = 0, wrong = 0;
    for (long i = 0; i < 1000000; i++) {
        wide a = pick(), b = pick();
        if (!b) continue;
        pairs++;
        if (test__udivti3(a, b) != a / b || test__umodti3(a, b) != a % b) wrong++;
        __int128 c = (__int128)a, d = (__int128)b;
        if (d == -1 && a == (wide)1 << 127) continue;
        if (test__divti3(c, d) != c / d || test__modti3(c, d) != c % d) wrong++;
    }
    printf("%lu pairs, %lu differences\n", pairs, wrong);
    return wrong != 0;
}
