// Same internal carriers and checked Core IDs as the release translation unit.
#include <string.h>
typedef struct {
    mk_slice_uint8_t supply, demand;
    mk_slice_uint32_t src, dst;
    mk_slice_uint8_t delivery, request;
    uint32_t root;
} graph;

#if defined(ALL_NODES)
#define ARGS &g->supply, &g->demand, &g->src, &g->dst, &g->delivery, &g->request
#define STORE(fn) do { \
    TOTALS result = fn(ARGS); \
    memcpy(out, result.f0.data, 64); memcpy(out + 64, result.f1.data, 64); out += 128; \
} while (0)
#elif defined(ROOT)
#define ARGS &g->supply, &g->demand, &g->src, &g->dst, &g->delivery, &g->request, g->root
#define STORE(fn) do { mk_a2_uint8_t result = fn(ARGS); memcpy(out, result.data, 2); out += 2; } while (0)
#else
#define STORE(fn) do { \
    mk_a64_uint8_t result = fn(&g->supply, &g->src, &g->dst); \
    memcpy(out, result.data, 64); out += 64; \
} while (0)
#endif

#define BATCH(name, fn) \
void name(graph *cases, size_t n, uint8_t *out, size_t count) { \
    for (size_t i = 0; i < count;) { \
        __asm__ __volatile__("" : : "r"(cases) : "memory"); \
        for (size_t j = 0; j < n && i < count; ++i, ++j) { \
            graph *g = &cases[j]; STORE(fn); \
        } \
    } \
}

BATCH(reference, TEACHER)
BATCH(fitted, PREVIEW)
