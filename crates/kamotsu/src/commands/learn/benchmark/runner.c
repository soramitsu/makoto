
// Mutable synthesis links a separate caller. Other modes append this runner
// to a proof-checked release translation unit.
// Each side traverses the same mutable input table. Expose all of its storage
// (including pointees) and the results to the compiler barrier once per pass.
// The call and output store can still inline and vectorize within a pass.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

static uint64_t learn_clock(void) {
    struct timespec t;
#ifdef LEARN_ABI
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) != 0) exit(2);
#else
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) exit(2);
#endif
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

#ifdef LEARN_ABI
// Mutable synthesis measures the exported library from an independent caller.
// Replicate the row table, not the source literals, within a fixed byte budget.
#define LEARN_ROOM ((16u << 20) / (sizeof(learn_row) + sizeof(learn_result)))
#define LEARN_CAP (LEARN_ROOM < LEARN_ROWS ? LEARN_ROWS : \
                   LEARN_ROOM > LEARN_CALL_LIMIT ? LEARN_CALL_LIMIT : LEARN_ROOM)
#define LEARN_MIN_NS 1000000
static learn_row learn_inputs[LEARN_CAP];
static learn_result learn_outputs[LEARN_CAP];

#include <dlfcn.h>

// All symbols are fixed by the checked public header. Local handles keep
// identically named exports in two different libraries independent.
static void *learn_load(const char *path) {
    void *handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!handle) {
        fprintf(stderr, "cannot load %s: %s\n", path, dlerror());
        exit(2);
    }
    return handle;
}

static void *learn_symbol(void *handle, const char *name) {
    dlerror();
    void *symbol = dlsym(handle, name);
    const char *error = dlerror();
    if (!symbol || error) {
        fprintf(stderr, "cannot resolve %s: %s\n", name, error ? error : "null address");
        exit(2);
    }
    return symbol;
}

static __attribute__((noinline)) uint64_t learn_run(int side, size_t repeats) {
    __typeof__(learn_left) step = side ? learn_right : learn_left;
    size_t calls = repeats * LEARN_ROWS;
    for (size_t r = 0; r < repeats; ++r)
        memcpy(learn_inputs + r * LEARN_ROWS, learn_initial, sizeof(learn_initial));
    uint64_t start = learn_clock();
    for (size_t i = 0; i < calls; ++i)
        learn_outputs[i] = LEARN_APPLY(step, i);
    uint64_t elapsed = learn_clock() - start;
    // No reset or validation in the interval. Still check every call,
    // including the active return payload and all mutable arguments.
    for (size_t i = 0; i < calls; ++i) {
        size_t row = i % LEARN_ROWS;
        if (!learn_equal(learn_outputs[i], learn_expected[side][row]) ||
            !learn_state_equal(&learn_inputs[i], &learn_after[0][row])) {
            fprintf(stderr, "%s disagrees with interpreter at benchmark row %zu\n",
                    side ? "candidate" : "teacher", row);
            exit(3);
        }
    }
    return elapsed;
}
#else
#define LEARN_CAP LEARN_CALL_LIMIT
#define LEARN_MIN_NS 100000

#ifndef LEARN_STATE_EQUAL
#define LEARN_STATE_EQUAL(i) 1
#endif

// A threshold search serves one request at a time. Time repetitions of
// each row separately, retaining the memory barriers between calls.
#ifdef LEARN_PER_INPUT
static size_t learn_index;
#define LEARN_BEGIN learn_index
#define LEARN_END (learn_index + 1)
#else
#define LEARN_BEGIN 0
#define LEARN_END LEARN_ROWS
#endif

// Release owned vectors and big integers before reusing their slots.
// Only the active rows own results. Keep the last pass alive for validation.
#ifdef LEARN_RELEASE_ROW
static void learn_release(void) {
    for (size_t i = LEARN_BEGIN; i < LEARN_END; ++i)
        LEARN_RELEASE_ROW(i);
}
#define LEARN_RELEASE() learn_release()
#else
#define LEARN_RELEASE() ((void)0)
#endif

#define LEARN_BATCH(name, call)                                            \
static __attribute__((noinline)) void name(size_t repeats) {               \
    for (size_t r = 0; r < repeats; ++r) {                                 \
        __asm__ __volatile__("" : : "r"(learn_inputs) : "memory");          \
        for (size_t i = LEARN_BEGIN; i < LEARN_END; ++i) {                 \
            learn_results[i] = (call);                                     \
        }                                                                   \
        __asm__ __volatile__("" : : "r"(learn_results) : "memory");         \
        if (r + 1 < repeats) LEARN_RELEASE();                              \
    }                                                                       \
}
LEARN_BATCH(learn_teacher, LEARN_TEACHER(i))
LEARN_BATCH(learn_candidate, LEARN_CANDIDATE(i))

static uint64_t learn_timed(int side, size_t repeats) {
    uint64_t start = learn_clock();
    if (side == 0) learn_teacher(repeats);
    else learn_candidate(repeats);
    uint64_t elapsed = learn_clock() - start;
    for (size_t i = LEARN_BEGIN; i < LEARN_END; ++i) {
        if (!learn_equal(learn_results[i], learn_expected[side][i]) ||
            !LEARN_STATE_EQUAL(i)) {
            fprintf(stderr, "%s disagrees with interpreter at benchmark row %zu\n",
                    side ? "candidate" : "teacher", i);
            LEARN_RELEASE();
            exit(3);
        }
    }
    LEARN_RELEASE();
    return elapsed;
}

static uint64_t learn_run(int side, size_t repeats) {
#ifdef LEARN_RESET
    // Each state transition starts with the original inputs. Check all
    // live results and referents before resetting. Time only the calls.
    uint64_t total = 0;
    for (size_t r = 0; r < repeats; ++r) {
        LEARN_RESET();
        total += learn_timed(side, 1);
    }
    return total;
#else
    return learn_timed(side, repeats);
#endif
}

#endif

static int learn_measure(void);

static int learn_calibrated(size_t repeats) {
    uint64_t a = learn_run(0, repeats);
    uint64_t b = learn_run(1, repeats);
    return (a >= LEARN_MIN_NS && b >= LEARN_MIN_NS) || a >= 10 * LEARN_MIN_NS || b >= 10 * LEARN_MIN_NS;
}

#ifdef LEARN_ABI
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    int first = argv[3][0] == '1';
    void *handles[2];
    handles[first] = learn_load(argv[first + 1]);
    handles[1 - first] = learn_load(argv[2 - first]);
    if (handles[0] == handles[1] && strcmp(argv[1], argv[2]) != 0) {
        fprintf(stderr, "native benchmark loaded one library for two different paths\n");
        return 2;
    }
    learn_left = (__typeof__(learn_left))learn_symbol(handles[0], LEARN_LEFT_NAME);
    learn_right = (__typeof__(learn_right))learn_symbol(handles[1], LEARN_RIGHT_NAME);
#else
int main(void) {
#endif
    // Bound runtime if code generation or the native environment misbehaves.
    alarm(30);
#ifdef LEARN_PER_INPUT
    for (learn_index = 0; learn_index < LEARN_ROWS; ++learn_index) {
        int status = learn_measure();
        if (status) return status;
        putchar('\n');
    }
    return 0;
#else
    return learn_measure();
#endif
}

static int learn_measure(void) {
    // Validate every answer before collecting samples. Calibrate the batch
    // for both functions together. Avoid inflating slow fallback workloads.
    uint64_t ns[LEARN_PAIRS][2];
#ifdef LEARN_PER_INPUT
    const size_t limit = LEARN_CAP;
#else
    const size_t limit = LEARN_CAP / LEARN_ROWS;
#endif
    for (size_t repeats = 1; repeats <= limit; repeats *= 2) {
        // A single preemption can make a sub-tick batch look long enough.
        if (2 * repeats <= limit &&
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
