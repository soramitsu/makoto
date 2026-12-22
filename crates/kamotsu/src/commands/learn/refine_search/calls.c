
#undef main
// The single-call executable has no allocator or stream instrumentation.
// macOS CLOCK_MONOTONIC can be coarser than the underlying hardware counter.
#ifdef __APPLE__
#include <mach/mach_time.h>
static mach_timebase_info_data_t learn_scale;
static uint64_t learn_tick(void) { return mach_absolute_time(); }
static uint64_t learn_ns(uint64_t ticks) {
    __uint128_t n = (__uint128_t)ticks * learn_scale.numer + learn_scale.denom - 1;
    n /= learn_scale.denom;
    if (n > UINT64_MAX) exit(4);
    return (uint64_t)n;
}
static uint64_t learn_resolution(void) {
    if (mach_timebase_info(&learn_scale) != KERN_SUCCESS ||
        !learn_scale.numer || !learn_scale.denom) exit(2);
    return learn_ns(1);
}
#else
static uint64_t learn_tick(void) { return learn_clock(); }
static uint64_t learn_ns(uint64_t ticks) { return ticks; }
static uint64_t learn_resolution(void) {
    struct timespec t;
    if (clock_getres(CLOCK_MONOTONIC, &t) != 0) exit(2);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
#endif

int main(void) {
    alarm(30);
    printf("%llu\n", (unsigned long long)learn_resolution());
    for (int pass = 0; pass < LEARN_CALL_PASSES; ++pass) {
        for (int k = 0; k < 2; ++k) {
            int side = (pass + k) % 2;
            for (size_t i = 0; i < LEARN_ROWS; ++i) {
#ifdef LEARN_RESET
                LEARN_RESET();
#endif
                __asm__ __volatile__("" : : "r"(learn_inputs) : "memory");
                uint64_t start = learn_tick();
                learn_results[i] = side ? LEARN_CANDIDATE(i) : LEARN_TEACHER(i);
                __asm__ __volatile__("" : : "r"(learn_results) : "memory");
                uint64_t end = learn_tick();
                if (end < start) return 2;
                if (!learn_equal(learn_results[i], learn_expected[side][i]) ||
                    !LEARN_STATE_EQUAL(i)) return 3;
                printf("%llu\n", (unsigned long long)learn_ns(end - start));
            }
            LEARN_RELEASE();
        }
    }
    return 0;
}
