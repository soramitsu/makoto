// Compiled in the generated release unit, with the compiler's internal
// slice and vector carriers. Check each length before copying the result.
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(mk_a2_uint8_t) == 2, "expected adjacent supply and demand bytes");

typedef struct {
    mk_slice_uint8_t x, y;
    mk_slice_uint32_t src, dst;
    uint64_t steps, expected;
} graph;

#define BATCH(name, fn)                                                                 \
int name(graph *graphs, size_t n, uint8_t *out, size_t count) {                          \
    for (size_t i = 0; i < count;) {                                                    \
        __asm__ __volatile__("" : : "r"(graphs) : "memory");                            \
        for (size_t j = 0; j < n && i < count; ++j, ++i) {                              \
            graph *g = &graphs[j];                                                      \
            mk_vec_mk_a2_uint8_t v = fn(&g->x, &g->y, &g->src, &g->dst, g->steps);       \
            int bad = v.len != g->expected || v.len > v.cap || (v.len && !v.ptr);       \
            if (!bad && v.len) memcpy(out, v.ptr, v.len * 2);                           \
            if (v.cap) free(v.ptr);                                                     \
            if (bad) return 1;                                                          \
            out += g->expected * 2;                                                     \
        }                                                                               \
    }                                                                                   \
    return 0;                                                                           \
}

BATCH(reference, TEACHER)
BATCH(fitted, PREVIEW)
