// Append to the release translation unit to call both functions on slices.
#include <stdlib.h>
#include <string.h>

typedef struct {
    mk_slice_uint8_t x;
    mk_slice_uint32_t src, dst;
    uint64_t expected_rows;
} graph;

// Validate each individual length before advancing through packed results.
// A missing row on one graph cannot cancel an extra row on the next graph.
static int store(mk_vec_uint8_t value, uint64_t rows, uint8_t *out) {
    int bad = value.len != rows || value.len > value.cap || (rows && !value.ptr);
    if (!bad && rows) memcpy(out, value.ptr, rows);
    if (value.cap) free(value.ptr);
    return bad;
}

#define BATCH(name, fn)                                                         \
int name(graph *cases, size_t n, uint8_t *out, size_t count) {                  \
    for (size_t i = 0; i < count;) {                                            \
        __asm__ __volatile__("" : : "r"(cases) : "memory");                      \
        for (size_t j = 0; j < n && i < count; ++i, ++j) {                      \
            graph *g = &cases[j];                                               \
            if (store(fn(&g->x, &g->src, &g->dst), g->expected_rows, out))     \
                return 1;                                                       \
            out += g->expected_rows;                                            \
        }                                                                       \
    }                                                                           \
    return 0;                                                                   \
}

BATCH(reference, TEACHER)
BATCH(fitted, PREVIEW)
