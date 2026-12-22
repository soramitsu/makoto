/* BigInt and BigUint (kotowari/05-toolchain.md 11.6).
 *
 * A value is canonical. When p is null the integer is `small`. Otherwise it does not fit
 * in an int64_t: p holds its magnitude, little-endian in base 2^64 without a leading zero
 * limb, and small is 1 or -1, its sign. Zero-initialized storage is therefore zero, equal
 * integers have one representation, and arithmetic within int64_t never allocates.
 *
 * Magnitudes are immutable and counted. refs is zero for the static storage of a literal,
 * which nothing writes or frees. Every function below borrows its operands and returns an
 * owned result. The emitter pairs each owned result with one mk_big_release. */
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>

struct mk_big_value {
    uint64_t refs;
    uint64_t len;
    const uint64_t *limb;
};
typedef struct { int64_t small; struct mk_big_value *p; } mk_big;
_Static_assert(sizeof(mk_big) == 16 && offsetof(mk_big, p) == 8, "mk_big layout");
_Static_assert(sizeof(struct mk_big_value) % sizeof(uint64_t) == 0, "limb alignment");
__extension__ typedef unsigned __int128 mk_big_wide;

#define MK_BIG_FN static inline __attribute__((unused))
/* Kept out of line: the callers are the inline word-sized paths. */
#define MK_BIG_SLOW static __attribute__((noinline, unused))

/* A unit with threads, and a library whose caller may have them, counts atomically. A new
 * reference is made from an existing one, so only the last release orders memory. */
#if defined(MK_BIG_SHARED)
#define MK_BIG_REFS(p) __atomic_load_n(&(p)->refs, __ATOMIC_RELAXED)
#define MK_BIG_MORE(p) ((void)__atomic_fetch_add(&(p)->refs, 1, __ATOMIC_RELAXED))
#define MK_BIG_LAST(p) (__atomic_fetch_sub(&(p)->refs, 1, __ATOMIC_ACQ_REL) == 1)
#else
#define MK_BIG_REFS(p) ((p)->refs)
#define MK_BIG_MORE(p) ((void)++(p)->refs)
#define MK_BIG_LAST(p) (--(p)->refs == 0)
#endif

MK_BIG_FN void mk_big_retain(mk_big x) {
    if (x.p && MK_BIG_REFS(x.p)) MK_BIG_MORE(x.p);
}
MK_BIG_FN void mk_big_release(mk_big x) {
    if (x.p && MK_BIG_REFS(x.p) && MK_BIG_LAST(x.p)) free(x.p);
}
/* Replace the value of an initialized slot: with an owned value, or with a borrowed one.
 * The new value is complete before the old one can be freed. */
MK_BIG_FN void mk_big_take(mk_big *slot, mk_big x) {
    mk_big old = *slot;
    *slot = x;
    mk_big_release(old);
}
MK_BIG_FN void mk_big_copy(mk_big *slot, mk_big x) {
    mk_big_retain(x);
    mk_big_take(slot, x);
}

static _Noreturn __attribute__((noinline, unused)) void mk_big_no_memory(void) {
    (void)fputs("arbitrary-precision integer allocation failed\012", stderr);
    exit(EXIT_FAILURE);
}
/* Zeroed limbs, for one operation. */
MK_BIG_SLOW uint64_t *mk_big_words(uint64_t n) {
    uint64_t *x = n > SIZE_MAX / 16 ? NULL : calloc((size_t)n + 1, sizeof(uint64_t));
    if (!x) mk_big_no_memory();
    return x;
}
/* An unpublished magnitude. Until mk_big_finish, len is its capacity. */
MK_BIG_SLOW struct mk_big_value *mk_big_new(uint64_t n) {
    struct mk_big_value *p = NULL;
    if (n <= SIZE_MAX / 16) p = calloc(1, sizeof(*p) + (size_t)n * sizeof(uint64_t));
    if (!p) mk_big_no_memory();
    p->refs = 1;
    p->len = n;
    p->limb = (const uint64_t *)(p + 1);
    return p;
}
MK_BIG_FN uint64_t *mk_big_room(struct mk_big_value *p) { return (uint64_t *)(p + 1); }

MK_BIG_FN mk_big mk_big_word(int64_t x) { return (mk_big){ .small = x }; }
/* The word 0 - m, for m at most 2^63. */
MK_BIG_FN int64_t mk_big_negated(uint64_t m) {
    return m > (uint64_t)INT64_MAX ? INT64_MIN : -(int64_t)m;
}
MK_BIG_FN int mk_big_is_word(uint64_t m, int negative) {
    return m <= (uint64_t)INT64_MAX + (negative != 0);
}
/* Publish the first n limbs. A value much smaller than its storage gets its own. */
MK_BIG_SLOW mk_big mk_big_finish(struct mk_big_value *p, uint64_t n, int negative) {
    uint64_t *x = mk_big_room(p);
    while (n && !x[n - 1]) --n;
    if (!n || (n == 1 && mk_big_is_word(x[0], negative))) {
        uint64_t m = n ? x[0] : 0;
        free(p);
        return mk_big_word(negative ? mk_big_negated(m) : (int64_t)m);
    }
    if (p->len > 2 * n + 2) {
        struct mk_big_value *q = mk_big_new(n);
        memcpy(mk_big_room(q), x, (size_t)n * sizeof(uint64_t));
        free(p);
        p = q;
    }
    p->len = n;
    return (mk_big){ .small = negative ? -1 : 1, .p = p };
}
MK_BIG_FN mk_big mk_big_from_words(uint64_t hi, uint64_t lo, int negative) {
    if (!hi && mk_big_is_word(lo, negative)) {
        return mk_big_word(negative ? mk_big_negated(lo) : (int64_t)lo);
    }
    struct mk_big_value *p = mk_big_new(2);
    mk_big_room(p)[0] = lo;
    mk_big_room(p)[1] = hi;
    return mk_big_finish(p, 2, negative);
}

MK_BIG_FN int mk_big_negative(mk_big x) { return x.small < 0; }
MK_BIG_FN int mk_big_is_zero(mk_big x) { return !x.p && !x.small; }

/* A magnitude for reading. The view must not move: a word is viewed in place. */
typedef struct { const uint64_t *limb; uint64_t len; uint64_t word; } mk_big_view;
MK_BIG_FN void mk_big_open(mk_big_view *v, mk_big x) {
    if (x.p) {
        v->limb = x.p->limb;
        v->len = x.p->len;
        return;
    }
    v->word = x.small < 0 ? 0 - (uint64_t)x.small : (uint64_t)x.small;
    v->limb = &v->word;
    v->len = v->word != 0;
}
MK_BIG_FN uint64_t mk_big_low(mk_big x) {
    if (x.p) return x.p->limb[0];
    return x.small < 0 ? 0 - (uint64_t)x.small : (uint64_t)x.small;
}
MK_BIG_FN uint64_t mk_big_high(mk_big x) { return x.p && x.p->len > 1 ? x.p->limb[1] : 0; }
/* Whether x has the machine type with this width and signedness. */
MK_BIG_FN int mk_big_fits(mk_big x, unsigned bits, int is_signed) {
    if (!x.p) {
        if (!is_signed) return x.small >= 0 && (bits >= 64 || !((uint64_t)x.small >> bits));
        if (bits >= 64) return 1;
        int64_t limit = (int64_t)1 << (bits - 1);
        return x.small >= -limit && x.small < limit;
    }
    if (!is_signed) return x.small > 0 && x.p->len <= bits / 64;
    if (bits <= 64 || x.p->len > 2) return 0;
    uint64_t top = mk_big_high(x), half = UINT64_C(1) << 63;
    return top < half || (x.small < 0 && top == half && !x.p->limb[0]);
}

/* Magnitudes. n counts limbs. Comparison needs both without leading zeros. */
MK_BIG_FN int mk_big_mag_cmp(const uint64_t *a, uint64_t an, const uint64_t *b, uint64_t bn) {
    if (an != bn) return an < bn ? -1 : 1;
    while (an--) {
        if (a[an] != b[an]) return a[an] < b[an] ? -1 : 1;
    }
    return 0;
}
/* r[0..an) = a + b, for an >= bn. The result is the carry. r may be a or b. */
MK_BIG_FN uint64_t mk_big_mag_add(uint64_t *r, const uint64_t *a, uint64_t an, const uint64_t *b, uint64_t bn) {
    uint64_t carry = 0, i = 0;
    for (; i < bn; ++i) {
        mk_big_wide t = (mk_big_wide)a[i] + b[i] + carry;
        r[i] = (uint64_t)t;
        carry = (uint64_t)(t >> 64);
    }
    for (; i < an; ++i) {
        uint64_t t = a[i] + carry;
        carry = t < carry;
        r[i] = t;
    }
    return carry;
}
/* r[0..an) = a - b, for an >= bn. The result is the borrow. r may be a or b. */
MK_BIG_FN uint64_t mk_big_mag_sub(uint64_t *r, const uint64_t *a, uint64_t an, const uint64_t *b, uint64_t bn) {
    uint64_t borrow = 0, i = 0;
    for (; i < bn; ++i) {
        uint64_t x = a[i], y = b[i], t = x - y;
        r[i] = t - borrow;
        borrow = (x < y) | (t < borrow);
    }
    for (; i < an; ++i) {
        uint64_t x = a[i];
        r[i] = x - borrow;
        borrow = x < borrow;
    }
    return borrow;
}
/* r[0..an) = |a - b| for an >= bn, whatever the leading limbs. Returns whether a < b. */
MK_BIG_FN int mk_big_mag_distance(uint64_t *r, const uint64_t *a, uint64_t an, const uint64_t *b, uint64_t bn) {
    uint64_t i = an;
    while (i > bn && !a[i - 1]) --i;
    int less = 0;
    if (i == bn) {
        while (i && a[i - 1] == b[i - 1]) --i;
        less = i && a[i - 1] < b[i - 1];
    }
    if (!less) {
        (void)mk_big_mag_sub(r, a, an, b, bn);
        return 0;
    }
    (void)mk_big_mag_sub(r, b, bn, a, bn);
    for (i = bn; i < an; ++i) r[i] = 0;
    return 1;
}
/* r[0..an + bn) = a * b, for an, bn >= 1. r overlaps neither operand. */
MK_BIG_SLOW void mk_big_mul_base(uint64_t *r, const uint64_t *a, uint64_t an, const uint64_t *b, uint64_t bn) {
    memset(r, 0, (size_t)an * sizeof(uint64_t));
    for (uint64_t i = 0; i < bn; ++i) {
        uint64_t carry = 0, y = b[i], *out = r + i;
        for (uint64_t j = 0; j < an; ++j) {
            mk_big_wide t = (mk_big_wide)a[j] * y + out[j] + carry;
            out[j] = (uint64_t)t;
            carry = (uint64_t)(t >> 64);
        }
        out[an] = carry;
    }
}
/* Below this many limbs Karatsuba's three products cost more than four. */
#define MK_BIG_KARATSUBA 24
/* Scratch for mk_big_mul_equal: 4m + 1 limbs for each m = ceil(n / 2) down to the base. */
#define MK_BIG_SCRATCH(n) (4 * (n) + 320)
/* r[0..2n) = a[0..n) * b[0..n). r, t and the operands are disjoint. */
MK_BIG_SLOW void mk_big_mul_equal(uint64_t *r, const uint64_t *a, const uint64_t *b, uint64_t n, uint64_t *t) {
    if (n < MK_BIG_KARATSUBA) {
        mk_big_mul_base(r, a, n, b, n);
        return;
    }
    /* a = a1 B^h + a0. The middle is a0 b0 + a1 b1 - (a1 - a0)(b1 - b0). */
    uint64_t h = n / 2, m = n - h;
    uint64_t *product = t + 2 * m + 1, *rest = t + 4 * m + 1;
    int opposite = mk_big_mag_distance(t, a + h, m, a, h) ^ mk_big_mag_distance(t + m, b + h, m, b, h);
    mk_big_mul_equal(product, t, t + m, m, rest);
    mk_big_mul_equal(r, a, b, h, rest);
    mk_big_mul_equal(r + 2 * h, a + h, b + h, m, rest);
    t[2 * m] = mk_big_mag_add(t, r + 2 * h, 2 * m, r, 2 * h);
    if (opposite) {
        t[2 * m] += mk_big_mag_add(t, t, 2 * m, product, 2 * m);
    } else {
        t[2 * m] -= mk_big_mag_sub(t, t, 2 * m, product, 2 * m);
    }
    (void)mk_big_mag_add(r + h, r + h, 2 * n - h, t, 2 * m + 1);
}
/* r[0..an + bn) = a * b, for an >= bn >= 1. A longer operand is cut into equal pieces. */
MK_BIG_SLOW void mk_big_mag_mul(uint64_t *r, const uint64_t *a, uint64_t an, const uint64_t *b, uint64_t bn) {
    if (bn < MK_BIG_KARATSUBA) {
        mk_big_mul_base(r, a, an, b, bn);
        return;
    }
    uint64_t *t = mk_big_words(2 * bn + MK_BIG_SCRATCH(bn));
    if (an == bn) {
        mk_big_mul_equal(r, a, b, bn, t);
        free(t);
        return;
    }
    memset(r, 0, (size_t)(an + bn) * sizeof(uint64_t));
    uint64_t i = 0;
    for (; an - i >= bn; i += bn) {
        mk_big_mul_equal(t, a + i, b, bn, t + 2 * bn);
        (void)mk_big_mag_add(r + i, r + i, an + bn - i, t, 2 * bn);
    }
    if (an != i) {
        mk_big_mag_mul(t, b, bn, a + i, an - i);
        (void)mk_big_mag_add(r + i, r + i, an + bn - i, t, an + bn - i);
    }
    free(t);
}

/* floor((hi 2^64 + lo) / d), for hi < d and d >= 2^63, from 64-bit divisions. C's 128-bit
 * division would call a compiler support function. */
MK_BIG_SLOW uint64_t mk_big_divide_words(uint64_t hi, uint64_t lo, uint64_t d) {
    const uint64_t half = UINT64_C(1) << 32, mask = half - 1;
    uint64_t d1 = d >> 32, d0 = d & mask, q[2];
    for (int i = 0; i < 2; ++i) {
        uint64_t next = i ? lo & mask : lo >> 32;
        uint64_t digit = hi / d1, rest = hi - digit * d1;
        while (digit >= half || digit * d0 > ((rest << 32) | next)) {
            --digit;
            rest += d1;
            if (rest >= half) break;
        }
        hi = (hi << 32) + next - digit * d;
        q[i] = digit;
    }
    return (q[0] << 32) + q[1];
}
/* floor((2^128 - 1) / d) - 2^64, for d >= 2^63. */
MK_BIG_FN uint64_t mk_big_inverse(uint64_t d) { return mk_big_divide_words(~d, UINT64_MAX, d); }
/* Moller and Granlund, Improved division by invariant integers (2011), algorithm 4. */
MK_BIG_FN uint64_t mk_big_step(uint64_t *rest, uint64_t hi, uint64_t lo, uint64_t d, uint64_t inverse) {
    mk_big_wide t = (mk_big_wide)inverse * hi + (((mk_big_wide)hi << 64) | lo);
    uint64_t q = (uint64_t)(t >> 64) + 1, r = lo - q * d;
    if (r > (uint64_t)t) {
        --q;
        r += d;
    }
    if (r >= d) {
        ++q;
        r -= d;
    }
    *rest = r;
    return q;
}
/* a[0..n) = a / d for d >= 2^63. Returns the remainder. */
MK_BIG_FN uint64_t mk_big_mag_div_word(uint64_t *a, uint64_t n, uint64_t d, uint64_t inverse) {
    uint64_t rest = 0;
    while (n--) a[n] = mk_big_step(&rest, rest, a[n], d, inverse);
    return rest;
}
MK_BIG_FN unsigned mk_big_leading_zeros(uint64_t x) { return (unsigned)__builtin_clzll(x); }
/* r[0..n) = a << s and r[0..n) = a >> s, for s < 64. The first returns the bits shifted out. */
MK_BIG_FN uint64_t mk_big_mag_shl(uint64_t *r, const uint64_t *a, uint64_t n, unsigned s) {
    uint64_t carry = 0;
    for (uint64_t i = 0; i < n; ++i) {
        uint64_t x = a[i];
        r[i] = (x << s) | carry;
        carry = s ? x >> (64 - s) : 0;
    }
    return carry;
}
MK_BIG_FN void mk_big_mag_shr(uint64_t *r, const uint64_t *a, uint64_t n, unsigned s) {
    for (uint64_t i = 0; i < n; ++i) {
        uint64_t above = i + 1 < n && s ? a[i + 1] << (64 - s) : 0;
        r[i] = (a[i] >> s) | above;
    }
}
/* Knuth's algorithm D. u[0..an] is the dividend and becomes the remainder in u[0..bn). The
 * divisor has bn >= 2 limbs and its top bit set, and u[an] is less than its top limb.
 * q[0..an - bn + 1) is the quotient. */
MK_BIG_SLOW void mk_big_mag_div(uint64_t *q, uint64_t *u, uint64_t an, const uint64_t *b, uint64_t bn) {
    uint64_t d1 = b[bn - 1], d0 = b[bn - 2], inverse = mk_big_inverse(d1);
    for (uint64_t j = an - bn + 1; j--;) {
        uint64_t top = u[j + bn], next = u[j + bn - 1], digit, rest;
        int wide = 0;
        if (top >= d1) {
            digit = UINT64_MAX;
            rest = next + d1;
            wide = rest < d1;
        } else {
            digit = mk_big_step(&rest, top, next, d1, inverse);
        }
        while (!wide && (mk_big_wide)digit * d0 > (((mk_big_wide)rest << 64) | u[j + bn - 2])) {
            --digit;
            rest += d1;
            wide = rest < d1;
        }
        uint64_t carry = 0;
        for (uint64_t i = 0; i < bn; ++i) {
            mk_big_wide t = (mk_big_wide)digit * b[i] + carry;
            uint64_t low = (uint64_t)t, x = u[i + j];
            u[i + j] = x - low;
            carry = (uint64_t)(t >> 64) + (x < low);
        }
        u[j + bn] = top - carry;
        if (top < carry) {
            --digit;
            u[j + bn] += mk_big_mag_add(u + j, u + j, bn, b, bn);
        }
        q[j] = digit;
    }
}

/* Below this many quotient limbs Knuth's division is faster than the recursion. */
#define MK_BIG_RECURSIVE 32
MK_BIG_SLOW void mk_big_div_part(uint64_t *q, uint64_t *u, const uint64_t *b, uint64_t n, uint64_t h, uint64_t *t);
/* Burnikel and Ziegler, Fast recursive division (1998). u has n + m limbs for m <= n and its
 * top n limbs are less than b, so the quotient has m limbs. The remainder replaces u[0..n)
 * and the limbs above it become zero. t has n limbs. */
MK_BIG_SLOW void mk_big_div_recursive(uint64_t *q, uint64_t *u, const uint64_t *b, uint64_t n, uint64_t m, uint64_t *t) {
    if (m < MK_BIG_RECURSIVE) {
        mk_big_mag_div(q, u, n + m - 1, b, n);
        return;
    }
    uint64_t low = m / 2;
    mk_big_div_part(q + low, u + low, b, n, m - low, t);
    mk_big_div_part(q, u, b, n, low, t);
}
/* As above for a quotient of h < n limbs. The top h limbs of b estimate it from above. */
MK_BIG_SLOW void mk_big_div_part(uint64_t *q, uint64_t *u, const uint64_t *b, uint64_t n, uint64_t h, uint64_t *t) {
    uint64_t low = n - h;
    if (mk_big_mag_cmp(u + n, h, b + low, h) < 0) {
        mk_big_div_recursive(q, u + low, b + low, h, h, t);
    } else {
        /* The tops are equal: the estimate is B^h - 1, with remainder middle + top of b. */
        for (uint64_t i = 0; i < h; ++i) {
            q[i] = UINT64_MAX;
            u[n + i] = 0;
        }
        u[n] = mk_big_mag_add(u + low, u + low, h, b + low, h);
    }
    if (h < low) {
        mk_big_mag_mul(t, b, low, q, h);
    } else {
        mk_big_mag_mul(t, q, h, b, low);
    }
    const uint64_t one = 1;
    uint64_t borrow = mk_big_mag_sub(u, u, n + 1, t, n);
    while (borrow) {
        (void)mk_big_mag_sub(q, q, h, &one, 1);
        borrow -= mk_big_mag_add(u, u, n + 1, b, n);
    }
}

MK_BIG_SLOW int mk_big_cmp_mag(mk_big a, mk_big b) {
    mk_big_view x, y;
    mk_big_open(&x, a);
    mk_big_open(&y, b);
    return mk_big_mag_cmp(x.limb, x.len, y.limb, y.len);
}
MK_BIG_FN int mk_big_cmp(mk_big a, mk_big b) {
    if (!a.p && !b.p) return (a.small > b.small) - (a.small < b.small);
    if ((a.small < 0) != (b.small < 0)) return a.small < 0 ? -1 : 1;
    int order = a.p == b.p ? 0 : mk_big_cmp_mag(a, b);
    return a.small < 0 ? -order : order;
}

/* a + b, or a - b when flip. */
MK_BIG_SLOW mk_big mk_big_sum(mk_big a, mk_big b, int flip) {
    mk_big_view x, y;
    mk_big_open(&x, a);
    mk_big_open(&y, b);
    const mk_big_view *more = &x, *less = &y;
    int an = a.small < 0, bn = (b.small < 0) ^ flip;
    if (mk_big_mag_cmp(x.limb, x.len, y.limb, y.len) < 0) {
        more = &y;
        less = &x;
    }
    int negative = more == &x ? an : bn;
    struct mk_big_value *p = mk_big_new(more->len + 1);
    uint64_t *r = mk_big_room(p);
    if (an == bn) {
        r[more->len] = mk_big_mag_add(r, more->limb, more->len, less->limb, less->len);
    } else {
        (void)mk_big_mag_sub(r, more->limb, more->len, less->limb, less->len);
    }
    return mk_big_finish(p, more->len + 1, negative);
}
MK_BIG_FN mk_big mk_big_add(mk_big a, mk_big b) {
    int64_t r;
    if (!a.p && !b.p && !__builtin_add_overflow(a.small, b.small, &r)) return mk_big_word(r);
    return mk_big_sum(a, b, 0);
}
MK_BIG_FN mk_big mk_big_sub(mk_big a, mk_big b) {
    int64_t r;
    if (!a.p && !b.p && !__builtin_sub_overflow(a.small, b.small, &r)) return mk_big_word(r);
    return mk_big_sum(a, b, 1);
}
MK_BIG_FN mk_big mk_big_neg(mk_big x) {
    if (!x.p || (x.p->len == 1 && x.p->limb[0] == UINT64_C(1) << 63)) return mk_big_sub(mk_big_word(0), x);
    mk_big_retain(x);
    x.small = -x.small;
    return x;
}
MK_BIG_SLOW mk_big mk_big_product(mk_big a, mk_big b) {
    mk_big_view x, y;
    mk_big_open(&x, a);
    mk_big_open(&y, b);
    if (!x.len || !y.len) return mk_big_word(0);
    const mk_big_view *more = x.len < y.len ? &y : &x, *less = x.len < y.len ? &x : &y;
    struct mk_big_value *p = mk_big_new(x.len + y.len);
    mk_big_mag_mul(mk_big_room(p), more->limb, more->len, less->limb, less->len);
    return mk_big_finish(p, x.len + y.len, (a.small < 0) != (b.small < 0));
}
MK_BIG_FN mk_big mk_big_mul(mk_big a, mk_big b) {
    int64_t r;
    if (!a.p && !b.p && !__builtin_mul_overflow(a.small, b.small, &r)) return mk_big_word(r);
    return mk_big_product(a, b);
}
/* The quotient rounded toward zero, or its remainder, which has the dividend's sign. */
MK_BIG_SLOW mk_big mk_big_divide(mk_big a, mk_big b, int want_rest) {
    mk_big_view x, y;
    mk_big_open(&x, a);
    mk_big_open(&y, b);
    /* A proof or a checked test excludes a zero divisor. It must not reach the loops. */
    if (!y.len || mk_big_mag_cmp(x.limb, x.len, y.limb, y.len) < 0) {
        if (!want_rest) return mk_big_word(0);
        mk_big_retain(a);
        return a;
    }
    unsigned shift = mk_big_leading_zeros(y.limb[y.len - 1]);
    uint64_t qn = x.len - y.len + 1;
    int negative = want_rest ? a.small < 0 : (a.small < 0) != (b.small < 0);
    struct mk_big_value *u = mk_big_new(x.len + 1);
    uint64_t *rest = mk_big_room(u);
    rest[x.len] = mk_big_mag_shl(rest, x.limb, x.len, shift);
    if (y.len == 1) {
        uint64_t d = y.limb[0] << shift;
        uint64_t last = mk_big_mag_div_word(rest, x.len + 1, d, mk_big_inverse(d));
        if (!want_rest) return mk_big_finish(u, x.len + 1, negative);
        free(u);
        return mk_big_from_words(0, last >> shift, negative);
    }
    struct mk_big_value *q = mk_big_new(qn);
    uint64_t *d = mk_big_words(y.len);
    (void)mk_big_mag_shl(d, y.limb, y.len, shift);
    if (y.len < MK_BIG_RECURSIVE || qn < MK_BIG_RECURSIVE) {
        mk_big_mag_div(mk_big_room(q), rest, x.len, d, y.len);
    } else {
        uint64_t *t = mk_big_words(y.len);
        for (uint64_t j = qn; j;) {
            uint64_t m = j % y.len ? j % y.len : y.len;
            j -= m;
            mk_big_div_recursive(mk_big_room(q) + j, rest + j, d, y.len, m, t);
        }
        free(t);
    }
    free(d);
    if (!want_rest) {
        free(u);
        return mk_big_finish(q, qn, negative);
    }
    free(q);
    mk_big_mag_shr(rest, rest, y.len, shift);
    return mk_big_finish(u, y.len, negative);
}
MK_BIG_FN int mk_big_word_division(mk_big a, mk_big b) {
    return !a.p && !b.p && b.small && !(a.small == INT64_MIN && b.small == -1);
}
MK_BIG_FN mk_big mk_big_div(mk_big a, mk_big b) {
    if (mk_big_word_division(a, b)) return mk_big_word(a.small / b.small);
    return mk_big_divide(a, b, 0);
}
MK_BIG_FN mk_big mk_big_rem(mk_big a, mk_big b) {
    if (mk_big_word_division(a, b)) return mk_big_word(a.small % b.small);
    return mk_big_divide(a, b, 1);
}

/* Bitwise operations on infinite two's-complement expansions. op is 0 for and, 1 for or
 * and 2 for exclusive or. One limb beyond the longer operand holds only sign bits. */
MK_BIG_FN uint64_t mk_big_bits_of(int op, uint64_t x, uint64_t y) {
    return op == 0 ? x & y : op == 1 ? x | y : x ^ y;
}
MK_BIG_SLOW mk_big mk_big_bitwise(mk_big a, mk_big b, int op) {
    mk_big_view x, y;
    mk_big_open(&x, a);
    mk_big_open(&y, b);
    uint64_t n = (x.len > y.len ? x.len : y.len) + 1;
    uint64_t xs = a.small < 0 ? UINT64_MAX : 0, ys = b.small < 0 ? UINT64_MAX : 0;
    uint64_t rs = mk_big_bits_of(op, xs, ys);
    uint64_t xc = xs & 1, yc = ys & 1, rc = rs & 1;
    struct mk_big_value *p = mk_big_new(n);
    uint64_t *r = mk_big_room(p);
    /* -m has the pattern ~m + 1, in both directions. */
    for (uint64_t i = 0; i < n; ++i) {
        uint64_t u = ((i < x.len ? x.limb[i] : 0) ^ xs) + xc;
        uint64_t v = ((i < y.len ? y.limb[i] : 0) ^ ys) + yc;
        xc = u < xc;
        yc = v < yc;
        r[i] = (mk_big_bits_of(op, u, v) ^ rs) + rc;
        rc = r[i] < rc;
    }
    return mk_big_finish(p, n, rs != 0);
}
MK_BIG_FN mk_big mk_big_and(mk_big a, mk_big b) {
    return !a.p && !b.p ? mk_big_word(a.small & b.small) : mk_big_bitwise(a, b, 0);
}
MK_BIG_FN mk_big mk_big_or(mk_big a, mk_big b) {
    return !a.p && !b.p ? mk_big_word(a.small | b.small) : mk_big_bitwise(a, b, 1);
}
MK_BIG_FN mk_big mk_big_xor(mk_big a, mk_big b) {
    return !a.p && !b.p ? mk_big_word(a.small ^ b.small) : mk_big_bitwise(a, b, 2);
}
/* -x - 1 */
MK_BIG_FN mk_big mk_big_not(mk_big x) {
    return !x.p ? mk_big_word(-1 - x.small) : mk_big_bitwise(x, mk_big_word(-1), 2);
}
MK_BIG_SLOW mk_big mk_big_shift_left(mk_big a, uint32_t k) {
    mk_big_view x;
    mk_big_open(&x, a);
    if (!x.len) return mk_big_word(0);
    uint64_t skip = k / 64, n = x.len + skip + 1;
    struct mk_big_value *p = mk_big_new(n);
    uint64_t *r = mk_big_room(p);
    r[n - 1] = mk_big_mag_shl(r + skip, x.limb, x.len, k % 64);
    return mk_big_finish(p, n, a.small < 0);
}
MK_BIG_FN mk_big mk_big_shl(mk_big a, uint32_t k) {
    if (!a.p && k < 63 && mk_big_low(a) <= (uint64_t)INT64_MAX >> k) return mk_big_word(a.small * ((int64_t)1 << k));
    return mk_big_shift_left(a, k);
}
/* floor(a / 2^k): a negative magnitude rounds up when a one bit is shifted out. */
MK_BIG_SLOW mk_big mk_big_shift_right(mk_big a, uint32_t k) {
    mk_big_view x;
    mk_big_open(&x, a);
    uint64_t skip = k / 64, lost = 0;
    int negative = a.small < 0;
    if (skip >= x.len) return mk_big_word(negative ? -1 : 0);
    uint64_t n = x.len - skip;
    struct mk_big_value *p = mk_big_new(n + 1);
    uint64_t *r = mk_big_room(p);
    mk_big_mag_shr(r, x.limb + skip, n, k % 64);
    if (negative) {
        lost = x.limb[skip] & ((UINT64_C(1) << (k % 64)) - 1);
        for (uint64_t i = 0; i < skip && !lost; ++i) lost = x.limb[i];
        uint64_t one = lost != 0;
        r[n] = mk_big_mag_add(r, r, n, &one, 1);
    }
    return mk_big_finish(p, n + 1, negative);
}
MK_BIG_FN mk_big mk_big_shr(mk_big a, uint32_t k) {
    if (a.p) return mk_big_shift_right(a, k);
    if (k > 63) k = 63;
    /* Shift a nonnegative word: a negative one has an implementation-defined shift. */
    return mk_big_word(a.small < 0 ? -1 - ((-1 - a.small) >> k) : a.small >> k);
}

/* The decimal digits end just before `end`. Returns their start. A limb needs at most 20. */
MK_BIG_SLOW unsigned char *mk_big_decimal(mk_big a, unsigned char *end) {
    const uint64_t chunk = UINT64_C(10000000000000000000);
    mk_big_view x;
    mk_big_open(&x, a);
    uint64_t n = x.len, inverse = mk_big_inverse(chunk), *t = mk_big_words(n);
    memcpy(t, x.limb, (size_t)n * sizeof(uint64_t));
    do {
        uint64_t part = mk_big_mag_div_word(t, n, chunk, inverse);
        while (n && !t[n - 1]) --n;
        for (int i = 0; i < 19 && (n || part || !i); ++i) {
            *--end = (unsigned char)(0x30u + part % 10);
            part /= 10;
        }
    } while (n);
    free(t);
    if (a.small < 0) *--end = 0x2d;
    return end;
}
MK_BIG_SLOW void mk_big_print(FILE *out, mk_big x) {
    uint64_t room = 20 * (x.p ? x.p->len : 1) + 1;
    unsigned char word[21], *text = word;
    if (x.p) {
        text = room > SIZE_MAX / 2 ? NULL : calloc((size_t)room, 1);
        if (!text) mk_big_no_memory();
    }
    unsigned char *start = mk_big_decimal(x, text + room);
    (void)fwrite(start, 1, (size_t)(text + room - start), out);
    if (x.p) free(text);
}
