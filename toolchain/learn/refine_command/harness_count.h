// The timing executable does not include this instrumentation. Count calls to
// the library emitter's C allocator and stream writer in a separate process.
// Requested sizes include full realloc requests, even if storage is reused.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static uint64_t learn_allocations, learn_requested, learn_writes, learn_written;

static void learn_add(uint64_t *n, size_t count, size_t size) {
    if (size && count > (UINT64_MAX - *n) / size) exit(4);
    *n += count * size;
}
static void *learn_malloc(size_t size) {
    learn_add(&learn_allocations, 1, 1);
    learn_add(&learn_requested, 1, size);
    return malloc(size);
}
static void *learn_calloc(size_t count, size_t size) {
    learn_add(&learn_allocations, 1, 1);
    learn_add(&learn_requested, count, size);
    return calloc(count, size);
}
static void *learn_realloc(void *p, size_t size) {
    learn_add(&learn_allocations, 1, 1);
    learn_add(&learn_requested, 1, size);
    return realloc(p, size);
}
static size_t learn_fwrite(const void *p, size_t size, size_t count, FILE *stream) {
    size_t n = fwrite(p, size, count, stream);
    learn_add(&learn_writes, 1, 1);
    learn_add(&learn_written, n, size);
    return n;
}
#define malloc learn_malloc
#define calloc learn_calloc
#define realloc learn_realloc
#define fwrite learn_fwrite
#define main learn_latency_main
