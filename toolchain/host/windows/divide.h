// Division of 128-bit integers. Clang calls these functions, and the C
// runtime of Visual Studio does not have them. The quotient is estimated
// with a divisor of 64 bits, as in Hacker's Delight, 9-4 and 9-5.
#ifdef MAKOTO_TEST_DIVISION
#define DIVISION(name) test##name
#else
#define DIVISION(name) name
#endif
typedef unsigned __int128 wide;

// (high:low) / d for high < d, by two digits of 32 bits.
static uint64_t divide_two(uint64_t high, uint64_t low, uint64_t d, uint64_t *rest) {
    int shift = __builtin_clzll(d);
    if (shift) {
        d <<= shift;
        high = high << shift | low >> (64 - shift);
        low <<= shift;
    }
    uint64_t top = d >> 32, end = d & UINT32_MAX, out = 0;
    for (int part = 32; part >= 0; part -= 32) {
        uint64_t next = low >> part & UINT32_MAX;
        uint64_t q = high / top, r = high % top;
        while (q > UINT32_MAX || q * end > (r << 32 | next)) {
            q--;
            r += top;
            if (r > UINT32_MAX) break;
        }
        high = (high << 32 | next) - q * d;
        out = out << 32 | q;
    }
    *rest = high >> shift;
    return out;
}

static wide divide_wide(wide a, wide b, wide *rest) {
    uint64_t high = (uint64_t)(a >> 64), top = (uint64_t)(b >> 64), r;
    if (!top) {
        uint64_t d = (uint64_t)b;
        wide q = (wide)(high / d) << 64;
        q |= divide_two(high % d, (uint64_t)a, d, &r);
        *rest = r;
        return q;
    }
    int shift = __builtin_clzll(top);
    wide half = a >> 1;
    uint64_t q = divide_two((uint64_t)(half >> 64), (uint64_t)half, (uint64_t)(b << shift >> 64), &r);
    q = (uint64_t)((wide)q << shift >> 63);
    if (q) q--;
    *rest = a - q * b;
    if (*rest >= b) { q++; *rest -= b; }
    return q;
}

wide DIVISION(__udivti3)(wide a, wide b) { wide r; return divide_wide(a, b, &r); }
wide DIVISION(__umodti3)(wide a, wide b) { wide r; divide_wide(a, b, &r); return r; }
__int128 DIVISION(__divti3)(__int128 a, __int128 b) {
    wide r, q = divide_wide(a < 0 ? -(wide)a : (wide)a, b < 0 ? -(wide)b : (wide)b, &r);
    return (__int128)((a < 0) != (b < 0) ? -q : q);
}
__int128 DIVISION(__modti3)(__int128 a, __int128 b) {
    wide r;
    divide_wide(a < 0 ? -(wide)a : (wide)a, b < 0 ? -(wide)b : (wide)b, &r);
    return (__int128)(a < 0 ? -r : r);
}
