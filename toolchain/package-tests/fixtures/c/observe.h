/* Counters for the memory operations of generated C, and functions that
   count and do what the C library does. */
#include <string.h>
static size_t moves;
static unsigned calls, chunks;
static int hits __attribute__((unused)), shifted __attribute__((unused)), fused __attribute__((unused)), observed __attribute__((unused));
static unsigned dispatched __attribute__((unused));
static inline void *observed_move(void *d, const void *s, size_t n) { ++moves; return memmove(d, s, n); }
static inline void *observed_fill(void *d, int byte, size_t n) { ++calls; return memset(d, byte, n); }
static inline void observed_chunk(void) { ++chunks; }
