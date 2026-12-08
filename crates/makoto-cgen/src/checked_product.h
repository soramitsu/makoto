/* Full-width multiplication predicates for checked integer arithmetic. */
#if defined(__has_builtin) && !defined(MK_MUL_TEST_PORTABLE)
#if __has_builtin(__builtin_mul_overflow)
#define MK_MUL_OVERFLOW __builtin_mul_overflow
#endif
#endif

static inline int mk_u64_product_exceeds(uint64_t x, uint64_t y, uint64_t limit) {
#ifdef MK_MUL_OVERFLOW
    uint64_t product;
    return MK_MUL_OVERFLOW(x, y, &product) || product > limit;
#else
    return x != 0 && y > limit / x;
#endif
}

static inline int mk_i64_product_overflows(int64_t x, int64_t y) {
#ifdef MK_MUL_OVERFLOW
    int64_t product;
    return MK_MUL_OVERFLOW(x, y, &product);
#else
    /* Unsigned magnitudes can represent |INT64_MIN|. */
    uint64_t left = x < 0 ? UINT64_C(0) - (uint64_t)x : (uint64_t)x;
    uint64_t right = y < 0 ? UINT64_C(0) - (uint64_t)y : (uint64_t)y;
    uint64_t limit = (UINT64_MAX >> 1) + (uint64_t)((x < 0) != (y < 0));
    return left != 0 && right > limit / left;
#endif
}
#undef MK_MUL_OVERFLOW
