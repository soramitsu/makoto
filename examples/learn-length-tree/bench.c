// Appended to the generated release translation unit. All pointers in a
// tree refer to the same arena, which is freed after the last repetition.
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

TREE *make_trees(const uint8_t *values, size_t width, size_t cases, int balanced) {
    if (!width || !cases || width > SIZE_MAX / 2 / cases) return NULL;
    TREE *forest = calloc(width * cases, sizeof(TREE));
    if (!forest) return NULL;
    for (size_t k = 0; k < cases; ++k) {
        TREE *row = forest + k * width;
        for (size_t i = 0; i < width; ++i) {
            row[i].f0 = values[(2*k)*width + i];
            row[i].f1 = values[(2*k + 1)*width + i];
            if (balanced) {
                if (2*i + 1 < width) row[i].f2 = &row[2*i + 1];
                if (2*i + 2 < width) row[i].f3 = &row[2*i + 2];
            } else if (i + 1 < width) {
                if ((i + k) % 2) row[i].f2 = &row[i + 1];
                else row[i].f3 = &row[i + 1];
            }
        }
    }
    return forest;
}

void release_trees(TREE *forest) { free(forest); }

_Static_assert(sizeof(mk_a2_uint8_t) == 2, "contiguous byte pairs");

// Use the oracle length for each case. Include empty results and never
// copy spare capacity or let a wrong size shift a subsequent answer.
static int store(mk_vec_mk_a2_uint8_t value, size_t rows, uint8_t *out) {
    int bad = value.len != rows || value.len > value.cap || (rows && !value.ptr);
    if (!bad && rows) memcpy(out, value.ptr, rows * 2);
    if (value.cap) free(value.ptr);
    return bad;
}

#define BATCH(name, fn)                                                             \
int name(TREE *forest, size_t width, size_t cases, const size_t *rows,              \
         uint8_t *out, size_t count) {                                               \
    for (size_t i = 0; i < count; ++i) {                                             \
        __asm__ __volatile__("" : : "r"(forest) : "memory");                         \
        size_t k = i % cases;                                                        \
        if (store(fn(&forest[k*width]), rows[k], out)) return 1;                     \
        out += rows[k] * 2;                                                          \
    }                                                                                \
    return 0;                                                                        \
}

BATCH(reference, TEACHER)
BATCH(fitted, PREVIEW)

struct probe {
    TREE *forest;
    size_t width, cases;
    const size_t *rows;
    const uint8_t *expected;
    int result;
};

static void *run_probe(void *arg) {
    struct probe *p = arg;
    size_t bytes = 0;
    for (size_t k = 0; k < p->cases; ++k) bytes += 2 * p->rows[k];
    uint8_t *out = malloc(bytes ? bytes : 1);
    if (!out) { p->result = 1; return NULL; }
    if (reference(p->forest, p->width, p->cases, p->rows, out, p->cases)
            || memcmp(out, p->expected, bytes)) p->result = 2;
    else if (fitted(p->forest, p->width, p->cases, p->rows, out, p->cases)
            || memcmp(out, p->expected, bytes)) p->result = 3;
    free(out);
    return NULL;
}

int small_stack_check(TREE *forest, size_t width, size_t cases, const size_t *rows,
                      const uint8_t *expected, size_t stack_bytes) {
    struct probe p = {forest, width, cases, rows, expected, 0};
    pthread_attr_t attrs;
    pthread_t worker;
    if (pthread_attr_init(&attrs)) return 4;
    int error = pthread_attr_setstacksize(&attrs, stack_bytes)
                || pthread_create(&worker, &attrs, run_probe, &p);
    pthread_attr_destroy(&attrs);
    if (error) return 5;
    if (pthread_join(worker, NULL)) abort();
    return p.result;
}
