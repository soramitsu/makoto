/* Test-only wrappers for calls from the generated echo translation unit.
 * Never hold the log mutex while the worker is suspended in a host call. */
#include "rt_abi.h"
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;

static void record(char kind, int64_t h, uint64_t start, uint64_t n,
                   int64_t result, const uint8_t *buffer, uint64_t cap) {
    if (pthread_mutex_lock(&lock)) abort();
    FILE *f = fopen("calls", "a");
    if (!f) abort();
    fprintf(f, "%c %" PRId64 " %" PRIu64 " %" PRIu64 " %" PRId64 " ",
            kind, h, start, n, result);
    for (uint64_t i = 0; i < cap; ++i) fprintf(f, "%02x", (unsigned)buffer[i]);
    fputc('\n', f);
    if (ferror(f) || fclose(f) || pthread_mutex_unlock(&lock)) abort();
}

int64_t observed_accept(int64_t listener, uint64_t deadline) {
    int64_t h = mk_os_accept(listener, deadline);
    record('A', listener, 0, 0, h, NULL, 0);
    return h;
}

int64_t observed_net_close(int64_t h) {
    int64_t rc = mk_os_net_close(h);
    record('C', h, 0, 0, rc, NULL, 0);
    return rc;
}

int64_t observed_recv(int64_t h, uint8_t *out, uint64_t cap, uint64_t start,
                      uint64_t n, uint64_t deadline) {
    if (cap > 4096) abort();
    uint8_t before[4096];
    memcpy(before, out, cap);
    int64_t rc = mk_os_recv(h, out, cap, start, n, deadline);
    for (uint64_t i = 0; i < cap; ++i) {
        if ((i < start || rc < 0 || i - start >= (uint64_t)rc) && out[i] != before[i]) abort();
    }
    record('R', h, start, n, rc, out, cap);
    return rc;
}

int64_t observed_send(int64_t h, const uint8_t *in, uint64_t cap, uint64_t start,
                      uint64_t n, uint64_t deadline) {
    if (cap > 4096) abort();
    uint8_t before[4096];
    memcpy(before, in, cap);
    int64_t rc = mk_os_send(h, in, cap, start, n, deadline);
    if (memcmp(before, in, cap)) abort();
    record('S', h, start, n, rc, before, cap);
    return rc;
}
