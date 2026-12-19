// Append to the release translation unit so both loops can inline the same
// public ABI. Inputs and outputs are shared with the Python correctness check.
typedef struct {
    mk_slice_uint8_t base, extra;
    mk_slice_uint32_t src, dst;
    mk_slice_uint8_t gain, loss;
    uint32_t root;
} graph;

#define BATCH(name, function)                                                 \
void name(const graph *cases, size_t rows, uint8_t *out, size_t count) {      \
    for (size_t i = 0; i < count;) {                                         \
        for (size_t j = 0; j < rows && i < count; ++j) {                    \
            const graph *g = &cases[j];                                      \
            out[i++] = function(&g->base, &g->extra, &g->src, &g->dst,       \
                                &g->gain, &g->loss, g->root);                 \
        }                                                                    \
    }                                                                        \
}

BATCH(reference, BENCH_REFERENCE)
BATCH(learned, BENCH_PREVIEW)
