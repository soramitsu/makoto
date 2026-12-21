// Appended to the generated C to share its slice and vector ABI.
typedef struct {
    mk_slice_uint8_t x, y;
} input_pair;

#ifdef CHECK_FAILURES
// The prepended allocator hook targets one actual allocation per call.
// Reserving a byte that already fits must not reach it a second time.
static inline void begin_call(unsigned fail_at) {
    fail_number = fail_at;
    attempts = 0;
}
static inline int check_calls(void) { return attempts == 1; }
#else
static inline void begin_call(unsigned fail_at) { (void)fail_at; }
static inline int check_calls(void) { return 1; }
#endif

#define BATCH(name, fn, fail_at)                                                  \
int name(input_pair *rows, size_t n, uint8_t *out, size_t count) {                 \
    for (size_t i = 0; i < count; ++i) {                                          \
        __asm__ __volatile__("" : : "r"(rows) : "memory");                        \
        input_pair *r = &rows[i % n];                                             \
        begin_call(fail_at);                                                      \
        mk_vec_uint8_t result = fn(&r->x, &r->y);                                 \
        size_t want = (fail_at) == 1 ? 0 : 2;                                     \
        int bad = !check_calls() || result.len != want || result.cap != want      \
                  || (want && !result.ptr);                                       \
        if (!bad && want) memcpy(out, result.ptr, want);                          \
        if (result.cap) free(result.ptr);                                         \
        if (bad) return 1;                                                        \
        out += want;                                                              \
    }                                                                             \
    return 0;                                                                     \
}

BATCH(reference, SPLIT, 2)
BATCH(candidate, JOINED, 2)
#ifdef CHECK_FAILURES
BATCH(reference_fail, SPLIT, 1)
BATCH(candidate_fail, JOINED, 1)
#endif
