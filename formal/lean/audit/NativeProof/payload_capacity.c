// The direct table fixture uses vectors with len == cap. Exercise the
// generated key and vector drops with spare capacity and a sentinel
// whose pointer is identical to that of a live allocation.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint8_t *allocation;
static uint64_t capacity;
static int owning;

static _Noreturn void fail(const char *message) {
    free(allocation);
    fprintf(stderr, "%s\n", message);
    exit(EXIT_FAILURE);
}

static void checked_free(void *p, uint64_t bytes, uint64_t alignment) {
    if (!owning || !allocation || p != allocation) fail("unexpected payload release");
    if (bytes != capacity || alignment != _Alignof(uint8_t)) fail("wrong payload request");
    allocation = NULL;
    free(p);
}

// Observe the actual size and align parameters in mk_heap_free before
// they are discarded. The other free site, inside mk_heap_realloc,
// has no size parameter and would be rejected with size zero.
enum { size = 0 };
#define free(p) checked_free((p), size, align)
#define main store_entry
#include "process.c"
#undef main
#undef free

static void destroy(int key, uint64_t len, uint64_t cap) {
    mk_s5 k = {{allocation, len, cap}};
    if (key) mk_drop_mk_s5(&k);
    else mk_drop_mk_vec_uint8_t(&k.f0);
}

static void exercise(int key, uint64_t len, uint64_t cap) {
    allocation = malloc(cap);
    if (!allocation) fail("payload allocation failed");
    capacity = cap;
    for (uint64_t i = 0; i < cap; ++i) allocation[i] = (uint8_t)(97 + i);

    owning = 0;
    destroy(key, 0, 0);
    for (uint64_t i = 0; i < cap; ++i)
        if (allocation[i] != (uint8_t)(97 + i)) fail("sentinel changed payload");

    owning = 1;
    destroy(key, len, cap);
    if (allocation) fail("missing payload release");
}

int main(void) {
    for (int key = 0; key <= 1; ++key) {
        exercise(key, 0, 3);
        exercise(key, 2, 5);
    }
    return 0;
}
