#ifndef PROBE_DISPATCH_H
#define PROBE_DISPATCH_H

#include <assert.h>
static size_t workers_seen;
#define DISPATCH_APPLY_AUTO ((void *)0)
static void dispatch_apply_f(size_t workers, void *queue, void *context,
                             void (*callback)(void *, size_t)) {
    assert(queue == DISPATCH_APPLY_AUTO);
    assert(workers >= 4 && workers <= 32);
    workers_seen = workers;
    for (size_t i = workers; i > 0; --i) callback(context, i - 1);
}

#endif
