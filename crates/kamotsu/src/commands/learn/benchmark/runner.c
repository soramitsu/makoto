
// Experimental runner appended to a proof-checked release translation unit.
// Each side traverses the same mutable input table. Expose all of its storage
// (including pointees) and the results to the compiler barrier once per pass.
// The call and output store can still inline and vectorize within a pass.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

#define LEARN_BATCH(name, call)                                            \
static __attribute__((noinline)) void name(size_t repeats) {               \
    for (size_t r = 0; r < repeats; ++r) {                                 \
        __asm__ __volatile__("" : : "r"(learn_inputs) : "memory");          \
        for (size_t i = 0; i < LEARN_ROWS; ++i) {                          \
            learn_results[i] = (call);                                     \
        }                                                                   \
        __asm__ __volatile__("" : : "r"(learn_results) : "memory");         \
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
            exit(3);
        }
    }
    return elapsed;
}

int main(void) {
    // Bound runtime if code generation or the native environment misbehaves.
    alarm(30);
    // Validate every answer before collecting samples. Calibrate the batch
    // for both functions together. Avoid inflating slow fallback workloads.
    size_t repeats = 1;
    for (;;) {
        uint64_t a = learn_run(0, repeats);
        uint64_t b = learn_run(1, repeats);
        if ((a >= 100000 && b >= 100000) || a >= 1000000 || b >= 1000000 ||
            LEARN_ROWS * (2 * repeats) > LEARN_CALL_LIMIT) break;
        repeats *= 2;
    }
    for (int i = 0; i < LEARN_WARMUPS; ++i) {
        (void)learn_run(i % 2, repeats);
        (void)learn_run(1 - i % 2, repeats);
    }
    printf("%zu %d %d %d\n", repeats, __clang_major__, __clang_minor__, __clang_patchlevel__);
    for (int i = 0; i < LEARN_PAIRS; ++i) {
        uint64_t ns[2];
        int first = i % 2;
        ns[first] = learn_run(first, repeats);
        ns[1 - first] = learn_run(1 - first, repeats);
        printf("%llu %llu\n", (unsigned long long)ns[0], (unsigned long long)ns[1]);
    }
    return 0;
}
