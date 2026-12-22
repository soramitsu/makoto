// Appended to the generated C so both entries use their private slice ABI.
#include <stdlib.h>
#include <string.h>

typedef struct {
    mk_slice_uint8_t x;
    mk_slice_uint32_t src, dst;
    uint64_t steps, expected;
} graph;

#define BATCH(name, fn)                                                         \
int name(graph *graphs, size_t n, uint8_t *out, size_t count) {                  \
    for (size_t i = 0; i < count; ++i) {                                        \
        __asm__ __volatile__("" : : "r"(graphs) : "memory");                    \
        graph *g = &graphs[i % n];                                              \
        mk_vec_uint8_t v = fn(&g->x, &g->src, &g->dst, g->steps);                \
        int bad = v.len != g->expected || v.len > v.cap || (v.len && !v.ptr);   \
        if (!bad && v.len) memcpy(out, v.ptr, v.len);                           \
        if (v.cap) free(v.ptr);                                                 \
        if (bad) return 1;                                                      \
        out += g->expected;                                                     \
    }                                                                           \
    return 0;                                                                   \
}

BATCH(reference, TEACHER)
BATCH(fitted, PREVIEW)
