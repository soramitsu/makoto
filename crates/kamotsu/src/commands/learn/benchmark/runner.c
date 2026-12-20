
// Experimental runner appended to a proof-checked release translation unit.
// Each side traverses the same mutable input table. Expose all of its storage
// (including pointees) and the results to the compiler barrier once per pass.
// The call and output store can still inline and vectorize within a pass.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

// For a vector result, the fixture releases every owned return before
// reusing its slot. Keep the last pass alive for the untimed comparison.
#ifndef LEARN_RELEASE
#define LEARN_RELEASE() ((void)0)
#endif

#define LEARN_BATCH(name, call)                                            \
static __attribute__((noinline)) void name(size_t repeats) {               \
    for (size_t r = 0; r < repeats; ++r) {                                 \
        __asm__ __volatile__("" : : "r"(learn_inputs) : "memory");          \
        for (size_t i = 0; i < LEARN_ROWS; ++i) {                          \
            learn_results[i] = (call);                                     \
        }                                                                   \
        __asm__ __volatile__("" : : "r"(learn_results) : "memory");         \
        if (r + 1 < repeats) LEARN_RELEASE();                              \
    }                                                                       \
}
LEARN_BATCH(learn_teacher, LEARN_TEACHER(i))
LEARN_BATCH(learn_candidate, LEARN_CANDIDATE(i))

static uint64_t learn_clock(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) exit(2);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static uint64_t learn_run(int side, size_t repeats) {
    uint64_t start = learn_clock();
    if (side == 0) learn_teacher(repeats);
    else learn_candidate(repeats);
    uint64_t elapsed = learn_clock() - start;
    for (size_t i = 0; i < LEARN_ROWS; ++i) {
        if (!learn_equal(learn_results[i], learn_expected[side][i])) {
            fprintf(stderr, "%s disagrees with interpreter at benchmark row %zu\n",
                    side ? "candidate" : "teacher", i);
            LEARN_RELEASE();
            exit(3);
        }
    }
    LEARN_RELEASE();
    return elapsed;
}

static int learn_calibrated(size_t repeats) {
    uint64_t a = learn_run(0, repeats);
    uint64_t b = learn_run(1, repeats);
    return (a >= 100000 && b >= 100000) || a >= 1000000 || b >= 1000000;
}

int main(void) {
    // Bound runtime if code generation or the native environment misbehaves.
    alarm(30);
    // Validate every answer before collecting samples. Calibrate the batch
    // for both functions together. Avoid inflating slow fallback workloads.
    uint64_t ns[LEARN_PAIRS][2];
    for (size_t repeats = 1; repeats <= LEARN_CALL_LIMIT / LEARN_ROWS; repeats *= 2) {
        // A single preemption can make a sub-tick batch look long enough.
        if (2 * repeats <= LEARN_CALL_LIMIT / LEARN_ROWS &&
            !(learn_calibrated(repeats) && learn_calibrated(repeats))) continue;
        for (int i = 0; i < LEARN_WARMUPS; ++i) {
            (void)learn_run(i % 2, repeats);
            (void)learn_run(1 - i % 2, repeats);
        }
        int count = 0;
        for (; count < LEARN_PAIRS; ++count) {
            int first = count % 2;
            ns[count][first] = learn_run(first, repeats);
            ns[count][1 - first] = learn_run(1 - first, repeats);
            if (!ns[count][0] || !ns[count][1]) break;
        }
        // Restart the entire experiment at a larger batch size. Never mix
        // repeat counts or keep just the positive samples of a fast model.
        if (count != LEARN_PAIRS) continue;
        printf("%zu %d %d %d\n", repeats, __clang_major__, __clang_minor__, __clang_patchlevel__);
        for (int i = 0; i < LEARN_PAIRS; ++i) {
            printf("%llu %llu\n", (unsigned long long)ns[i][0], (unsigned long long)ns[i][1]);
        }
        return 0;
    }
    fprintf(stderr, "native timer did not advance at the batch limit\n");
    return 2;
}
