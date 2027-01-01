/* Generated from Makoto Core. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include <string.h>
_Static_assert(CHAR_BIT == 8 && UCHAR_MAX == 255, "byte width");
_Static_assert(sizeof(uint8_t) == 1 && sizeof(uint16_t) == 2 &&
               sizeof(uint32_t) == 4 && sizeof(uint64_t) == 8, "word widths");
_Static_assert(INT64_MIN == -INT64_MAX - 1, "signed interpretation");
_Static_assert(sizeof(unsigned int) <= sizeof(uint64_t), "unsigned arithmetic promotions");
_Static_assert(sizeof(void *) == 8 && sizeof(uintptr_t) == 8 &&
               sizeof(size_t) == 8, "target pointer and length widths");

#if defined(__clang__) || defined(__GNUC__)
#define MK_UNUSED_LOCAL __attribute__((unused))
#else
#define MK_UNUSED_LOCAL
#endif
typedef unsigned __int128 mk_u128;
_Static_assert(sizeof(mk_u128) == 16 && sizeof(__int128) == 16, "128-bit integer widths");
#if defined(__clang__)
#define MK_ATOMIC_LOAD(p) __c11_atomic_load((p), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_STORE(p, v) __c11_atomic_store((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_SWAP(p, v) __c11_atomic_exchange((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_CAS(p, e, v) __c11_atomic_compare_exchange_strong((p), (e), (v), __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_ADD(p, v) __c11_atomic_fetch_add((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_SUB(p, v) __c11_atomic_fetch_sub((p), (v), __ATOMIC_SEQ_CST)
#else
#define MK_ATOMIC_LOAD(p) __atomic_load_n((p), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_STORE(p, v) __atomic_store_n((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_SWAP(p, v) __atomic_exchange_n((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_CAS(p, e, v) __atomic_compare_exchange_n((p), (e), (v), 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_ADD(p, v) __atomic_fetch_add((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_SUB(p, v) __atomic_fetch_sub((p), (v), __ATOMIC_SEQ_CST)
#endif


typedef struct { uint8_t sentinel; } mk_unit;
_Static_assert(sizeof(mk_unit) == 1, "mk_unit layout");
typedef struct { _Atomic uint64_t value; } mk_atomic_uint64_t;
_Static_assert(offsetof(mk_atomic_uint64_t, value) == 0 && sizeof(mk_atomic_uint64_t) == sizeof(uint64_t), "mk_atomic_uint64_t layout");

extern void mk_rt_main(int, char **, void (*)(void *), void *, uint32_t, uint32_t);
extern void mk_rt_main_single(int, char **, void (*)(void *), void *, uint32_t, uint32_t);
extern void mk_rt_set_max_handles(uint32_t);
extern uint64_t mk_rt_spawn(void (*)(void *, void *), void *, uint64_t);
extern void mk_rt_join(uint64_t, void *);
extern void mk_rt_detach(uint64_t, void (*)(void *));
extern void mk_rt_cancel(uint64_t);
extern void mk_rt_yield(void);
extern int64_t mk_rt_park(uint64_t);
extern void mk_rt_unpark(uint64_t);
extern uint64_t mk_rt_current(void);
extern uint64_t mk_rt_task_id(uint64_t);
extern uint32_t mk_rt_workers(void);
static mk_unit mk_fn5(void);

static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}

static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
}
/* Variable-time division of magnitudes, d != 0. All divides fit in 64 bits. */
static inline mk_u128 mk_w_udiv(mk_u128 n, mk_u128 d) {
    if (d > (n >> 1)) return n >= d;
    if (d <= UINT32_MAX) {
        /* Divide the high half, then bring down two 32-bit digits. Each
         * remainder is less than d, so appending a digit fits in 64 bits. */
        uint64_t high = (uint64_t)(n >> 64), divisor = (uint64_t)d;
        uint64_t mid = ((high % divisor) << 32) | (uint32_t)(n >> 32);
        uint64_t low = ((mid % divisor) << 32) | (uint32_t)n;
        return ((mk_u128)(high / divisor) << 64) | ((mk_u128)(mid / divisor) << 32) | (low / divisor);
    }
    if (d >> 96) {
        /* q < 2^32, so the discarded fraction changes the quotient by
         * at most one. Here d <= n/2, making underflow unambiguous. */
        uint64_t q = (uint64_t)(n >> 64) / (uint64_t)(d >> 64);
        mk_u128 r = n - d * q;
        if (r >= d) --q;
        return q;
    }
    /* 2^32 <= d < 2^96. Consume the longest word-sized prefix that
     * leaves whole base-2^32 digits. Below 2^96 only one digit remains.
     * If d exceeds a word, the prefix quotient is zero. */
    int first = n >> 96 ? 32 : 0;
    uint64_t high = (uint64_t)(n >> (first + 32));
    mk_u128 q = 0, r = high;
    unsigned shift = 64;
    if (!(d >> 64)) {
        q = high / (uint64_t)d;
        r = high % (uint64_t)d;
        shift = 32;
    }
    /* Normalize the upper word, ignoring low bits outside the final
     * 32-bit window. At entry this word has between 33 and 64 bits. */
    uint64_t top = (uint64_t)(d >> (shift - 32));
    for (unsigned step = 16; step; step >>= 1) {
        if (!(top >> (64 - step))) { top <<= step; shift -= step; }
    }
    uint64_t den = top >> 32; /* d >> shift, in [2^31, 2^32). */
    for (int i = 32; i >= 0; i -= 32) {
        if (i > first) continue;
        r = (r << 32) | (uint32_t)(n >> i);
        /* r < d * 2^32 so the numerator fits a word and the estimated
         * digit exceeds the true digit by at most 2^32 / den <= 2.
         * The exact difference lies in [-2*d,d), so its sign bit is
         * reliable even when the trial product wraps modulo 2^128. */
        uint64_t digit = (uint64_t)(r >> shift) / den;
        r -= digit * d;
        /* Two fixed corrections. A loop can lower to a 128-bit divide. */
        if (r >> 127) { --digit; r += d; }
        if (r >> 127) { --digit; r += d; }
        q = (q << 32) | digit;
    }
    return q;
}
static inline mk_u128 mk_w_quotient(mk_u128 a, mk_u128 b, int is_signed) {
    int negative_a = is_signed && (a >> 127), negative_b = is_signed && (b >> 127);
    mk_u128 q = mk_w_udiv(negative_a ? (mk_u128)0 - a : a, negative_b ? (mk_u128)0 - b : b);
    return negative_a != negative_b ? (mk_u128)0 - q : q;
}
static inline mk_u128 mk_w_div(mk_u128 a, mk_u128 b, int is_signed) {
    if (b == 0) return 0;
    /* Zero high halves also rule out negative signed operands. */
    if (!((a | b) >> 64)) return (uint64_t)a / (uint64_t)b;
    return mk_w_quotient(a, b, is_signed);
}


static void mk_decimal_pair(unsigned char *out, unsigned pair) {
    static const unsigned char pairs[] =
        "00010203040506070809" "10111213141516171819" "20212223242526272829"
        "30313233343536373839" "40414243444546474849" "50515253545556575859"
        "60616263646566676869" "70717273747576777879" "80818283848586878889"
        "90919293949596979899";
    /* Console bytes are ASCII even with a different C execution character set. */
    out[0] = (unsigned char)(0x30u + (pairs[2u * pair] - (unsigned char)'0'));
    out[1] = (unsigned char)(0x30u + (pairs[2u * pair + 1u] - (unsigned char)'0'));
}

static void mk_decimal(uint64_t magnitude, uint8_t negative) {
    unsigned char bytes[21];
    size_t i = sizeof bytes;
    while (magnitude >= UINT64_C(100)) {
        i -= 2;
        mk_decimal_pair(bytes + i, (unsigned)(magnitude % UINT64_C(100)));
        magnitude /= UINT64_C(100);
    }
    if (magnitude >= UINT64_C(10)) {
        i -= 2;
        mk_decimal_pair(bytes + i, (unsigned)magnitude);
    } else {
        bytes[--i] = (unsigned char)(0x30u + magnitude);
    }
    if (negative) bytes[--i] = 0x2d;
    (void)fwrite(bytes + i, 1, sizeof bytes - i, stdout);
}

static mk_unit mk_fn5(void) {
    MK_UNUSED_LOCAL mk_atomic_uint64_t v0, v1;
    MK_UNUSED_LOCAL mk_u128 v6, v7, v8;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v9;
    MK_ATOMIC_STORE(&(v0).value, UINT64_C(41));
    v1 = v0;
    v2 = MK_ATOMIC_FETCH_ADD(&(v1).value, UINT64_C(1));
    v3 = v2;
    v4 = MK_ATOMIC_LOAD(&(v1).value);
    v5 = v4;
    v6 = ((mk_u128)UINT64_C(18446744073709551615));
    v7 = (((mk_u128)(v6)) + ((mk_u128)(v6)));
    v8 = mk_w_div(((mk_u128)(v7)), ((mk_u128)((((mk_u128)UINT64_C(1) << 64) | (mk_u128)UINT64_C(0)))), 0);
    mk_decimal(v3, 0);
    (void)fwrite("\012", 1, 1, stdout); (void)fflush(stdout);
    mk_decimal(v5, 0);
    (void)fwrite("\012", 1, 1, stdout); (void)fflush(stdout);
    v9 = mk_i_narrow((uint64_t)((mk_u128)(v8)), 64);
    mk_decimal(v9, 0);
    (void)fwrite("\012", 1, 1, stdout); (void)fflush(stdout);
    return (mk_unit){0};
}
static void mk_entry(void *ret) {
    (void)&mk_fn5;
    (void)mk_fn5();
    *(uint8_t *)ret = 0;
}
int main(int argc, char **argv) {
    uint8_t status = 0;
    mk_rt_set_max_handles(UINT32_C(65536));
    mk_rt_main(argc, argv, mk_entry, &status, UINT32_C(4), UINT32_C(256));
    return (int)status;
}
