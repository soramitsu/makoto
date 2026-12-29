#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include "parallel.c"

static size_t calls;
static size_t expected_end;
static uint64_t destination;
static const uint64_t source = 42;
static const uint64_t arguments[] = {43, 44};

static void capture(void *out, const void *in, size_t first, size_t count,
                    const uint64_t *args) {
    assert(out == &destination && in == &source && args == arguments);
    assert(first <= expected_end && count == expected_end - first);
    ++calls;
    expected_end = first;
}

static void check(size_t count, size_t grain) {
    calls = 0;
    expected_end = count;
#if defined(__APPLE__)
    workers_seen = 0;
    size_t quotient = count / grain;
    size_t expected_workers = quotient < 4 ? 0 : quotient > 32 ? 32 : quotient;
#endif
    mk_parallel_apply(&destination, &source, count, grain, arguments, capture);
    assert(expected_end == 0);
#if defined(__APPLE__)
    assert(workers_seen == expected_workers);
    assert(calls == (expected_workers ? expected_workers : 1));
#else
    assert(calls == 1);
#endif
}

int main(void) {
    for (size_t count = 0; count < 97; ++count)
        for (size_t grain = 1; grain < 34; ++grain) check(count, grain);
    check(SIZE_MAX, 1);
    check(SIZE_MAX, 2);
    check(SIZE_MAX, SIZE_MAX / 4);
    check(SIZE_MAX, SIZE_MAX);
}
