/* Hooks for private, single-boot audit processes only. */
#ifndef MAKOTO_SAIL_HEAP_H
#define MAKOTO_SAIL_HEAP_H
#include <stdint.h>
#include <stddef.h>
void sail_heap_stack(void *);
void sail_heap_install(void);
void sail_heap_open(void);
void sail_heap_step(void);
void sail_heap_close(void);
size_t sail_heap_index(const void *, size_t, size_t, size_t);
void *sail_heap_bits(void *, int);
#endif
