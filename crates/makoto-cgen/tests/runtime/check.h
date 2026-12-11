/* Shared helpers of the C test harness for the Makoto host runtime. Not part of the
 * runtime. A failed check prints its location and aborts, so a sanitizer or the test
 * driver sees the failure. */
#ifndef MK_CHECK_H
#define MK_CHECK_H

#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _GNU_SOURCE 1
#endif

#include <errno.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../src/rt_abi.h"

#define MK_NO_DEADLINE_FOR_TESTS UINT64_MAX

#define CHECK(cond)                                                                    \
    do {                                                                               \
        if (!(cond)) {                                                                 \
            fprintf(stderr, "%s:%d: check failed: %s\n", __FILE__, __LINE__, #cond);   \
            abort();                                                                   \
        }                                                                              \
    } while (0)

#define CHECK_EQ(actual, expected)                                                     \
    do {                                                                               \
        long long check_a = (long long)(actual), check_e = (long long)(expected);      \
        if (check_a != check_e) {                                                      \
            fprintf(stderr, "%s:%d: %s is %lld, expected %s = %lld\n", __FILE__,       \
                    __LINE__, #actual, check_a, #expected, check_e);                   \
            abort();                                                                   \
        }                                                                              \
    } while (0)

/* xorshift64*: a deterministic generator for random arguments and canaries. */
static inline uint64_t rng_next(uint64_t *s) {
    uint64_t x = *s ? *s : 0x9E3779B97F4A7C15u;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *s = x;
    return x * 0x2545F4914F6CDD1Du;
}

static inline void note(const char *what) {
    fprintf(stderr, "  ok  %s\n", what);
}

#endif
