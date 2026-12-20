// Appended to the release translation unit. Graph matches learn-features.
#include <stdlib.h>
#include <string.h>
typedef struct {
    mk_slice_uint8_t supply, demand;
    mk_slice_uint32_t src, dst;
    mk_slice_uint8_t delivery, request;
    uint32_t root;
} graph;

#ifdef TWO_CHANNELS
typedef mk_vec_mk_a2_uint8_t result_vec;
#define ARGS &g->supply, &g->demand, &g->src, &g->dst, &g->delivery, &g->request
#else
typedef mk_vec_uint8_t result_vec;
#define ARGS &g->supply, &g->src, &g->dst
#endif

// Prefix each answer with its actual row count. Reserve output space from
// the known input shape, so an incorrect length cannot overrun the buffer
// or shift the next graph's answer. Only copy the vector's live bytes.
static inline uint8_t *consume(result_vec v, uint64_t expected, uint8_t *out) {
    uint64_t length = v.len;
    if (length > v.cap || (length && !v.ptr)) length = UINT64_MAX;
    memcpy(out, &length, sizeof(length));
    out += sizeof(length);
    if (length && length == expected) memcpy(out, v.ptr, length * sizeof(*v.ptr));
    if (v.cap) free(v.ptr);
    return out + expected * sizeof(*v.ptr);
}

#define BATCH(name, fn)                                                     \
void name(graph *cases, size_t n, int invalid, uint8_t *out, size_t count) { \
    for (size_t i = 0; i < count;) {                                        \
        __asm__ __volatile__("" : : "r"(cases) : "memory");                  \
        for (size_t j = 0; j < n && i < count; ++i, ++j) {                  \
            graph *g = &cases[j];                                           \
            out = consume(fn(ARGS), invalid ? 0 : g->supply.len, out);       \
        }                                                                     \
    }                                                                         \
}

BATCH(reference, TEACHER)
BATCH(fitted, PREVIEW)
