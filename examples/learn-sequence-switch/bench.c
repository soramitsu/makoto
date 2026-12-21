// Appended to the release translation unit. Check each result before
// copying its bytes so output lengths cannot cancel across cases.
#include <stdlib.h>
#include <string.h>

typedef struct {
    mk_slice_uint8_t x;
    mk_slice_uint32_t src, dst;
    mk_slice_uint8_t bonus;
    uint64_t rows;
} graph;

_Static_assert(sizeof(mk_a3_uint8_t) == 3, "unexpected row layout");

#define BATCH(name, fn)                                                          \
int name(graph *cases, size_t n, uint8_t *out, size_t count) {                   \
    for (size_t i = 0; i < count;) {                                             \
        __asm__ __volatile__("" : : "r"(cases) : "memory");                      \
        for (size_t j = 0; j < n && i < count; ++j, ++i) {                       \
            graph *g = &cases[j];                                                \
            mk_vec_mk_a3_uint8_t v = fn(&g->x, &g->src, &g->dst, &g->bonus);    \
            int bad = v.len != g->rows || v.len > v.cap || (v.len && !v.ptr);    \
            if (!bad && v.len) memcpy(out, v.ptr, v.len * 3);                    \
            if (v.cap) free(v.ptr);                                              \
            if (bad) return 1;                                                   \
            out += 3 * g->rows;                                                  \
        }                                                                        \
    }                                                                            \
    return 0;                                                                    \
}

BATCH(reference, TEACHER)
BATCH(fitted, PREVIEW)
