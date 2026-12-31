/* One checked multiplication for each unit of the exponent is the model. */
__extension__ typedef __int128 wide;
#define TIMES(name, type, word, radix, cap, call) \
static void name(word x, uint64_t e) { \
    type v; \
    memcpy(&v, &x, sizeof v); \
    uint32_t ok = e <= cap; \
    for (uint64_t j = 0; ok && j < e; ++j) ok = !__builtin_mul_overflow(v, (type)radix, &v); \
    word out = 42, want = 42; \
    if (ok) memcpy(&want, &v, sizeof v); \
    if (call(x, e, &out) != ok || out != want) abort(); \
} \
static void name##_edges(void) { \
    const word top = (word)((word)1 << (sizeof(word) * 8 - 1)); \
    type factor = 1; \
    for (uint64_t e = 0; e <= cap; ++e) { \
        type low, high; \
        const word below = (word)(top - 1); \
        memcpy(&low, &top, sizeof low); \
        memcpy(&high, &below, sizeof high); \
        const type edges[] = {(type)(low / factor), (type)(high / factor)}; \
        for (int k = 0; k < 2; ++k) for (int d = -1; d <= 1; ++d) { \
            type v; \
            word x; \
            if (__builtin_add_overflow(edges[k], (type)d, &v)) continue; \
            memcpy(&x, &v, sizeof x); \
            name(x, e); \
        } \
        name((word)-1, e); \
        name(0, e); \
        name(1, e); \
        if (e < cap) factor = (type)(factor * (type)radix); \
    } \
    name(0, cap + 1); \
    name(1, UINT64_MAX); \
}
TIMES(tens_i8, int8_t, uint8_t, 10, 2, TENS_I8)
TIMES(twos_i8, int8_t, uint8_t, 2, 6, TWOS_I8)
TIMES(times_i16, int16_t, uint16_t, 3, 9, TIMES_I16)
TIMES(times_i32, int32_t, uint32_t, 10, 9, TIMES_I32)
TIMES(times_i64, int64_t, uint64_t, 10, 18, TIMES_I64)
TIMES(times_i128, wide, mk_u128, 10, 38, TIMES_I128)
int main(void) {
    tens_i8_edges();
    twos_i8_edges();
    times_i16_edges();
    times_i32_edges();
    times_i64_edges();
    times_i128_edges();
    for (int x = -128; x <= 127; ++x) for (uint64_t e = 0; e <= 255; ++e) {
        tens_i8((uint8_t)x, e);
        twos_i8((uint8_t)x, e);
    }
    return 0;
}
