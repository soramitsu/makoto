// The script appends these loops to the C file emitted by makotoc so that
// Clang can inline and vectorize both sides equally. Each call fills a batch.
#define TONE_BATCH(name, fn) \
void name(const uint16_t *x, uint8_t *out, size_t n) { \
    for (size_t i = 0; i < n; ++i) out[i] = fn(x[i]); \
}

#define SEARCH_BATCH(name, fn) \
void name(uint32_t *keys, size_t n, const uint32_t *queries, uint64_t *out, size_t count) { \
    mk_slice_uint32_t data = {keys, n}; \
    for (size_t i = 0; i < count; ++i) { \
        mk_opt_uint64_t result = fn(&data, queries[i]); \
        out[i] = result.tag ? result.value : UINT64_MAX; \
    } \
}

TONE_BATCH(reference_tone, makoto_7learned_4tone_exact)
TONE_BATCH(fitted_tone, makoto_7learned_4tone_preview)
SEARCH_BATCH(reference_index, makoto_7learned_6search_binary_search)
SEARCH_BATCH(fitted_index, makoto_7learned_6search_lookup)
