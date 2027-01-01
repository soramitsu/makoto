/* Every allocation of the unit after this point is counted in mk_live_blocks. */
static long mk_live_blocks;
static inline __attribute__((unused)) void *counted_calloc(size_t count, size_t size) {
    void *p = calloc(count, size);
    mk_live_blocks += p != 0;
    return p;
}
static inline __attribute__((unused)) void *counted_malloc(size_t size) {
    void *p = malloc(size);
    mk_live_blocks += p != 0;
    return p;
}
static inline __attribute__((unused)) void *counted_realloc(void *old, size_t size) {
    void *p = realloc(old, size);
    mk_live_blocks += !old && p;
    return p;
}
static inline __attribute__((unused)) void counted_free(void *p) {
    mk_live_blocks -= p != 0;
    free(p);
}
#define calloc counted_calloc
#define malloc counted_malloc
#define realloc counted_realloc
#define free counted_free
