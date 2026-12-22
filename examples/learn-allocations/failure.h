// Prepend to the emitted translation unit for this benchmark only.
#include <stdlib.h>

static volatile unsigned failed_prefix, attempts;
static void *try_calloc(size_t n, size_t size) {
    attempts++;
    return attempts <= failed_prefix ? NULL : calloc(n, size);
}

#define calloc(n, size) try_calloc(n, size)
