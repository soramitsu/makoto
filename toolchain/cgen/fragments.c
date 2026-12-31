// The fixed C text of the back end that has no file of its own. table.mkt
// copies each section into cg_files.mkt, from the line after its marker to
// the next marker. A section with a # line can begin or end inside a
// function, so this file is not a C program by itself.
//@ header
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
//@ clear_registers_guard
#if !defined(__clang__) || !defined(__has_attribute) || !(defined(__x86_64__) || defined(__aarch64__))
#error "#[clear_registers] needs clang on an x86-64 or AArch64 target"
#elif !__has_attribute(zero_call_used_regs) || !__has_attribute(disable_tail_calls)
#error "#[clear_registers] needs a clang with zero_call_used_regs and disable_tail_calls"
#endif
//@ local_declarations
#if defined(__clang__) || defined(__GNUC__)
#define MK_UNUSED_LOCAL __attribute__((unused))
#else
#define MK_UNUSED_LOCAL
#endif
//@ owned_stdin
#if defined(__APPLE__) && defined(getc_unlocked)
#define MK_STDIN_LOCK() flockfile(stdin)
#define MK_STDIN_BYTE() getc_unlocked(stdin)
#define MK_STDIN_UNLOCK() funlockfile(stdin)
#else
#define MK_STDIN_LOCK() ((void)0)
#define MK_STDIN_BYTE() fgetc(stdin)
#define MK_STDIN_UNLOCK() ((void)0)
#endif
//@ checked_fault
static _Noreturn void mk_checked_fault(const char *message, size_t length, int status) {
    (void)fwrite(message, 1, length, stderr);
    exit(status);
}
//@ decimal_pairs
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
//@ decimal_digits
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
//@ decimal_plain

static void mk_decimal(uint64_t magnitude, uint8_t negative) {
    unsigned char bytes[21];
    size_t i = sizeof bytes;
//@ decimal_byte

static void mk_decimal_byte(uint64_t magnitude, uint8_t negative, unsigned char byte) {
    unsigned char bytes[22];
    size_t i = sizeof bytes;
    bytes[--i] = byte;
//@ mk_i_mask
static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}
//@ mk_i_narrow
static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
}
//@ mk_i_neg
static inline uint64_t mk_i_neg(uint64_t x, unsigned width) {
    return mk_i_narrow(UINT64_C(0) - x, width);
}
//@ mk_i_signed
static inline int64_t mk_i_signed(uint64_t x, unsigned width) {
    uint64_t mask = mk_i_mask(width);
    x &= mask;
    if (width < 64) {
        // Bias the unsigned word around zero. Both cast operands fit in int64_t.
        uint64_t sign = (mask >> 1) + 1;
        return (int64_t)(x ^ sign) - (int64_t)sign;
    }
    if (x > (mask >> 1)) return -1 - (int64_t)(mask - x);
    return (int64_t)x;
}
//@ mk_i_negative
static inline int mk_i_negative(uint64_t x, unsigned width, int is_signed) {
    return is_signed && x > (mk_i_mask(width) >> 1);
}
//@ mk_i_magnitude
static inline uint64_t mk_i_magnitude(uint64_t x, unsigned width, int negative) {
    return negative ? mk_i_neg(x, width) : x;
}
//@ mk_i_signed_sum_fails
static inline int mk_i_signed_sum_fails(uint64_t a, uint64_t b, unsigned width, int subtract) {
    return mk_signed_sum_overflows(mk_i_signed(a, width), mk_i_signed(b, width), width, subtract);
}
//@ mk_i_add_fails
static inline int mk_i_add_fails(uint64_t a, uint64_t b, unsigned width, int is_signed) {
    uint64_t result = mk_i_narrow(a + b, width);
    uint64_t sign = UINT64_C(1) << ((width - 1U) & 63U);
    if (is_signed) return ((a ^ result) & (b ^ result) & sign) != 0;
    return result < a;
}
//@ mk_i_sub_fails
static inline int mk_i_sub_fails(uint64_t a, uint64_t b, unsigned width, int is_signed) {
    uint64_t result = mk_i_narrow(a - b, width);
    uint64_t sign = UINT64_C(1) << ((width - 1U) & 63U);
    if (is_signed) return ((a ^ b) & (a ^ result) & sign) != 0;
    return a < b;
}
//@ mk_i_mul_fails
static inline int mk_i_mul_fails(uint64_t a, uint64_t b, unsigned width, int is_signed) {
    if (!is_signed) return mk_u64_product_exceeds(a, b, mk_i_mask(width));
    int64_t x = mk_i_signed(a, width), y = mk_i_signed(b, width);
    if (width == 64) return mk_i64_product_overflows(x, y);
    // Every product of two signed words of at most 32 bits fits in int64_t.
    int64_t product = x * y;
    int64_t max = (int64_t)(mk_i_mask(width) >> 1);
    return product < -max - 1 || product > max;
}
//@ mk_i_signed_narrow_fails
static inline int mk_i_signed_narrow_fails(uint64_t x, unsigned src, unsigned dst) {
    uint64_t mask = mk_i_mask(dst);
    uint64_t bias = (mask >> 1) + 1;
    // Adding the bias modulo the source width maps the valid signed interval to [0, mask].
    return mk_i_narrow(x + bias, src) > mask;
}
//@ mk_i_shr
static inline uint64_t mk_i_shr(uint64_t x, uint64_t k, unsigned width, int is_signed) {
    k &= (width - 1U) & 63U;
    if (!is_signed) return x >> k;
    uint64_t mask = mk_i_mask(width);
    uint64_t sign = (mask >> 1) + 1;
    // x ^ sign biases the signed value by 2^(width-1), a multiple of 2^k.
    // Subtracting the shifted bias recovers the floor quotient, modulo the word width.
    return (((x ^ sign) >> k) - (sign >> k)) & mask;
}
//@ mk_i_udivrem
static inline uint64_t mk_i_udivrem(uint64_t a, uint64_t b, int remainder) {
    if (b == 0) return 0;
    return remainder ? a % b : a / b;
}
//@ mk_i_sdivrem
static inline uint64_t mk_i_sdivrem(uint64_t a, uint64_t b, unsigned width, int remainder) {
    if (b == 0) return 0;
    // Signed MIN / -1 and MIN % -1 are undefined in C. Word negation wraps.
    if (width >= 32 && b == mk_i_mask(width)) return remainder ? 0 : mk_i_neg(a, width);
    int64_t numerator = mk_i_signed(a, width), denominator = mk_i_signed(b, width);
    if (width <= 32) {
        int32_t n = (int32_t)numerator, d = (int32_t)denominator;
        return mk_i_narrow((uint64_t)(remainder ? n % d : n / d), width);
    }
    return (uint64_t)(remainder ? numerator % denominator : numerator / denominator);
}
//@ wide_prelude
typedef unsigned __int128 mk_u128;
_Static_assert(sizeof(mk_u128) == 16 && sizeof(__int128) == 16, "128-bit integer widths");
//@ mk_w_add_fails
static inline int mk_w_add_fails(mk_u128 a, mk_u128 b, int is_signed) {
    mk_u128 r = a + b;
    if (is_signed) return (((a ^ r) & (b ^ r)) >> 127) != 0;
    return r < a;
}
//@ mk_w_sub_fails
static inline int mk_w_sub_fails(mk_u128 a, mk_u128 b, int is_signed) {
    mk_u128 r = a - b;
    if (is_signed) return (((a ^ b) & (a ^ r)) >> 127) != 0;
    return a < b;
}
//@ mk_w_mul_fails
/* Magnitudes multiplied in 64-bit halves: no compiler support routine is called. */
static inline int mk_w_mul_fails(mk_u128 a, mk_u128 b, int is_signed) {
    int negative = 0;
    if (is_signed && (a >> 127)) { a = (mk_u128)0 - a; negative = !negative; }
    if (is_signed && (b >> 127)) { b = (mk_u128)0 - b; negative = !negative; }
    uint64_t ah = (uint64_t)(a >> 64), al = (uint64_t)a, bh = (uint64_t)(b >> 64), bl = (uint64_t)b;
    if (ah && bh) return 1;
    mk_u128 cross = (mk_u128)ah * bl + (mk_u128)al * bh;
    if (cross >> 64) return 1;
    mk_u128 low = (mk_u128)al * bl;
    mk_u128 product = (cross << 64) + low;
    if (product < low) return 1;
    if (!is_signed) return 0;
    return product > ((mk_u128)1 << 127) - (mk_u128)(negative ? 0 : 1);
}
//@ mk_w_lt
static inline int mk_w_lt(mk_u128 a, mk_u128 b, int is_signed) {
    mk_u128 bias = is_signed ? (mk_u128)1 << 127 : 0;
    return (a ^ bias) < (b ^ bias);
}
//@ mk_w_shr
static inline mk_u128 mk_w_shr(mk_u128 x, uint64_t k, int is_signed) {
    k &= 127U;
    if (!is_signed) return x >> k;
    mk_u128 sign = (mk_u128)1 << 127;
    /* x ^ sign biases the value by 2^127, a multiple of 2^k (see mk_i_shr). */
    return ((x ^ sign) >> k) - (sign >> k);
}
//@ mk_w_udiv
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
//@ mk_w_quotient
static inline mk_u128 mk_w_quotient(mk_u128 a, mk_u128 b, int is_signed) {
    int negative_a = is_signed && (a >> 127), negative_b = is_signed && (b >> 127);
    mk_u128 q = mk_w_udiv(negative_a ? (mk_u128)0 - a : a, negative_b ? (mk_u128)0 - b : b);
    return negative_a != negative_b ? (mk_u128)0 - q : q;
}
//@ mk_w_div
static inline mk_u128 mk_w_div(mk_u128 a, mk_u128 b, int is_signed) {
    if (b == 0) return 0;
    /* Zero high halves also rule out negative signed operands. */
    if (!((a | b) >> 64)) return (uint64_t)a / (uint64_t)b;
    return mk_w_quotient(a, b, is_signed);
}
//@ mk_w_rem
static inline mk_u128 mk_w_rem(mk_u128 a, mk_u128 b, int is_signed) {
    if (b == 0) return 0;
    if (!((a | b) >> 64)) return (uint64_t)a % (uint64_t)b;
    /* Compute a - q*b in the unsigned carrier. This recovers the signed
     * remainder too, including zero for MIN / -1. A nearby quotient with
     * the same operands can reuse the single pure division call. */
    return a - b * mk_w_quotient(a, b, is_signed);
}
//@ atomic_prelude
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
//@ runtime_declarations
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
//@ lock_declarations
extern void mk_rt_lock(mk_lock *);
extern void mk_rt_unlock(mk_lock *);
//@ runtime_heap
extern void *mk_heap_alloc(uint64_t, uint64_t);
extern void *mk_heap_realloc(void *, uint64_t, uint64_t, uint64_t);
extern void mk_heap_free(void *, uint64_t, uint64_t);
//@ process_alloc
static inline void *mk_heap_alloc(uint64_t size, uint64_t align) {
    (void)align;
    return calloc(1, size ? (size_t)size : 1);
}
//@ process_realloc
static inline void *mk_heap_realloc(void *p, uint64_t old_size, uint64_t new_size, uint64_t align) {
    void *q = mk_heap_alloc(new_size, align);
    if (q && p) {
        memcpy(q, p, (size_t)(old_size < new_size ? old_size : new_size));
        free(p);
    }
    return q;
}
//@ library_alloc
static inline void *mk_heap_alloc(uint64_t size, uint64_t align) {
    (void)align;
    return malloc(size ? (size_t)size : 1);
}
//@ library_realloc
static inline void *mk_heap_realloc(void *p, uint64_t old_size, uint64_t new_size, uint64_t align) {
    (void)old_size;
    (void)align;
    return realloc(p, new_size ? (size_t)new_size : 1);
}
//@ c_free
static inline void mk_heap_free(void *p, uint64_t size, uint64_t align) {
    (void)size;
    (void)align;
    free(p);
}
//@ vec_grow
static inline void *mk_vec_grow(void *ptr, uint64_t len, uint64_t *cap, uint64_t n, uint64_t size, uint64_t align, uint8_t *ok) {
    const uint64_t limit = UINT64_C(4611686018427387904) / size;
    *ok = 1;
    if (n <= *cap - len) return ptr;
    *ok = 0;
    if (len > limit || n > limit - len) return ptr;
    uint64_t want = len + n;
    uint64_t next = *cap <= limit / 2 && *cap * 2 > want ? *cap * 2 : want;
    void *grown = mk_heap_realloc(*cap ? ptr : 0, *cap * size, next * size, align);
    if (!grown) return ptr;
    *cap = next;
    *ok = 1;
    return grown;
}
//@ intrinsic_fault
static _Noreturn void mk_intrinsic_fault(void) {
    (void)fputs("intrinsic precondition violated\012", stderr);
    exit(EXIT_FAILURE);
}
//@ lock_type
typedef struct { uint32_t word; } mk_lock;
_Static_assert(sizeof(mk_lock) == 4, "mk_lock layout");
//@ big_library_header
/* BigInt and BigUint. The value is small when p is null. Otherwise small is its sign, 1 or
 * -1, and p holds a magnitude that does not fit in int64_t. A zero-initialized object is 0.
 *
 * Every object owns one count of its magnitude, which any thread can release. A function
 * borrows the integers in its arguments, and its result belongs to the caller. An exclusive
 * argument is updated in place, releasing the integers it replaces. A BigUint argument must
 * not be negative. Running out of memory ends the process with a failure status. */
struct mk_big_value;
typedef struct { int64_t small; struct mk_big_value *p; } mk_big;
/* The integer whose magnitude has these n limbs, little-endian in base 2^64. */
mk_big mk_big_import(const uint64_t *limb, size_t n, int negative);
/* Store the low limbs of |x|, at most room of them. Returns the number that |x| has. */
size_t mk_big_export(mk_big x, uint64_t *limb, size_t room);
/* Another owned copy of x, and the end of an owned one. */
mk_big mk_big_share(mk_big x);
void mk_big_discard(mk_big x);
//@ big_library_functions
EXPORT mk_big NAME_import(const uint64_t *limb, size_t n, int negative) {
    struct mk_big_value *p = mk_big_new(n);
    if (n) memcpy(mk_big_room(p), limb, n * sizeof(uint64_t));
    return mk_big_finish(p, n, negative != 0);
}
EXPORT size_t NAME_export(mk_big x, uint64_t *limb, size_t room) {
    mk_big_view v;
    mk_big_open(&v, x);
    size_t n = (size_t)v.len < room ? (size_t)v.len : room;
    if (n) memcpy(limb, v.limb, n * sizeof(uint64_t));
    return (size_t)v.len;
}
EXPORT mk_big NAME_share(mk_big x) {
    mk_big_retain(x);
    return x;
}
EXPORT void NAME_discard(mk_big x) {
    mk_big_release(x);
}
//@ interleave_target
#if defined(__aarch64__) || defined(__arm64__)
enum { mk_interleave64 = 1 };
#else
enum { mk_interleave64 = 0 };
#endif
