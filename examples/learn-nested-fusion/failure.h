// Inject into the process allocator only in the --failures benchmark.
#include <stdlib.h>

static volatile unsigned fail_number, attempts;
static void *checked_calloc(size_t n, size_t size) {
    attempts += 1;
    return attempts == fail_number ? NULL : calloc(n, size);
}

#define CHECK_FAILURES
#define calloc(n, size) checked_calloc(n, size)
