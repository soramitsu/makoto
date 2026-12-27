#include <limits.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
_Static_assert(CHAR_BIT == 8 && sizeof(uint64_t) == 8 && sizeof(size_t) == 8
               && UINTPTR_MAX == SIZE_MAX, "expected the flat 64-bit target");
typedef void (*range_fn)(void *, const void *, size_t, size_t, const uint64_t *);
static void capture(void *out, const void *in, size_t first, size_t count, const uint64_t *args) {
    (void)out; (void)in; (void)first; (void)count; (void)args;
}
#define scalar_chunk capture
#define paired_chunk capture
static int calls;
static void mk_parallel_apply(void *out, const void *in, size_t count, size_t grain,
                             const uint64_t *args, range_fn callback) {
    (void)out; (void)in; (void)count; (void)grain; (void)args; (void)callback;
    ++calls;
}
