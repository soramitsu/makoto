#include <stdint.h>
typedef unsigned __int128 mk_u128;
static inline mk_u128 mk_w_udivrem(mk_u128 n, mk_u128 d, mk_u128 *remainder) {
    if (d > n) { *remainder = n; return 0; }
    if (!(n >> 64)) { *remainder = (uint64_t)n % (uint64_t)d; return (uint64_t)n / (uint64_t)d; }
    mk_u128 q = 0, r = 0;
    for (int i = 127; i >= 0; --i) {
        int carry = (int)(r >> 127);
        r = (r << 1) | ((n >> i) & 1U);
        if (carry || r >= d) { r -= d; q |= (mk_u128)1 << i; }
    }
    *remainder = r;
    return q;
}
static inline mk_u128 mk_w_divrem(mk_u128 a, mk_u128 b, int is_signed, int remainder) {
    if (b == 0) return 0;
    int negative_a = is_signed && (a >> 127), negative_b = is_signed && (b >> 127);
    mk_u128 r, q = mk_w_udivrem(negative_a ? (mk_u128)0 - a : a, negative_b ? (mk_u128)0 - b : b, &r);
    /* Truncating division: the remainder takes the dividend's sign. MIN / -1 wraps to MIN. */
    if (remainder) return negative_a ? (mk_u128)0 - r : r;
    return negative_a != negative_b ? (mk_u128)0 - q : q;
}
typedef struct { mk_u128 quotient, remainder; } pair;
pair previous(mk_u128 a, mk_u128 b) {
    return (pair){mk_w_divrem(a, b, 0, 0), mk_w_divrem(a, b, 0, 1)};
}
