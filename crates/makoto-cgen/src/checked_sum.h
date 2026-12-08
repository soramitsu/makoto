/* x and y are signed values representable at width 32 or 64. */
#if defined(__has_builtin) && !defined(MK_SUM_TEST_PORTABLE)
#if __has_builtin(__builtin_add_overflow) && __has_builtin(__builtin_sub_overflow)
#define MK_NATIVE_SIGNED_SUM 1
#endif
#endif
static inline int mk_signed_sum_overflows(int64_t x, int64_t y, unsigned width, int subtract) {
#ifdef MK_NATIVE_SIGNED_SUM
    if (width == 32) {
        int32_t result;
        return subtract ? __builtin_sub_overflow((int32_t)x, (int32_t)y, &result)
                        : __builtin_add_overflow((int32_t)x, (int32_t)y, &result);
    }
    int64_t result;
    return subtract ? __builtin_sub_overflow(x, y, &result) : __builtin_add_overflow(x, y, &result);
#else
    uint64_t a = (uint64_t)x, b = (uint64_t)y;
    uint64_t sign = UINT64_C(1) << (width - 1);
    if (subtract) return ((a ^ b) & (a ^ (a - b)) & sign) != 0;
    uint64_t sum = a + b;
    return ((a ^ sum) & (b ^ sum) & sign) != 0;
#endif
}
#undef MK_NATIVE_SIGNED_SUM
