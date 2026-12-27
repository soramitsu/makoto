// Appended to the existing batch functions so their private slice types
// never cross a dynamic library boundary. All workloads and expected bytes
// come from the Makoto generator. Time only a call to the original batch.
#ifdef calloc
#undef calloc
#endif
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAX_CASES = 512, MAX_LENGTH = 4097, MAX_BYTES = 4 * 1024 * 1024 };
static uint8_t expected[MAX_BYTES], output[MAX_BYTES];
static size_t used;

static void take(void *buf, size_t n) {
    if (n && fread(buf, 1, n, stdin) != n) {
        fputs("short benchmark input\n", stderr);
        exit(1);
    }
}

static uint32_t word(void) {
    uint8_t b[4];
    take(b, 4);
    return b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24;
}

static void label(size_t n) {
    if (n > MAX_BYTES - used) exit(1);
    take(expected + used, n);
    used += n;
}

#if KIND != 9
// Copy each slice into owned storage before the timed interval.
static mk_slice_uint8_t bytes(void) {
    size_t n = word();
    if (n > MAX_LENGTH) exit(1);
    uint8_t *data = malloc(n + 1);
    if (!data) exit(1);
    take(data, n);
    return (mk_slice_uint8_t){data, n};
}
#endif

#if KIND < 6
static graph batch[MAX_CASES];
static mk_slice_uint32_t indices(void) {
    size_t n = word();
    if (n > MAX_LENGTH) exit(1);
    uint32_t *data = malloc((n + 1) * sizeof(*data));
    if (!data) exit(1);
    uint8_t encoded[MAX_LENGTH * 2];
    take(encoded, 2 * n);
    for (size_t i = 0; i < n; ++i)
        data[i] = encoded[2*i] | (uint32_t)encoded[2*i+1] << 8;
    return (mk_slice_uint32_t){data, n};
}

static void receive(size_t n, unsigned schedule) {
    if (schedule) exit(1);
    for (size_t i = 0; i < n; ++i) {
        graph *g = &batch[i];
        g->x = bytes();
#if KIND == 4
        g->y = bytes();
#elif KIND == 5
        g->bonus = bytes();
#endif
        g->src = indices();
        g->dst = indices();
#if KIND == 0
        g->expected_rows = word();
        label(g->expected_rows);
#elif KIND == 5
        g->rows = word();
        label(3 * g->rows);
#else
        g->steps = word();
        g->expected = word();
        label((KIND == 4 ? 2 : 1) * g->expected);
#endif
    }
}
static void release(size_t n) {
    for (size_t i = 0; i < n; ++i) {
        free(batch[i].x.data);
        free(batch[i].src.data);
        free(batch[i].dst.data);
#if KIND == 4
        free(batch[i].y.data);
#elif KIND == 5
        free(batch[i].bonus.data);
#endif
    }
}
#elif KIND < 9
static input_pair batch[MAX_CASES];
static void receive(size_t n, unsigned schedule) {
    if (schedule > 1) exit(1);
    for (size_t i = 0; i < n; ++i) {
        batch[i].x = bytes();
        batch[i].y = bytes();
        if (!schedule) label(2);
    }
}
static void release(size_t n) {
    for (size_t i = 0; i < n; ++i) {
        free(batch[i].x.data);
        free(batch[i].y.data);
    }
}
#else
static uint8_t batch[256];
static void receive(size_t n, unsigned schedule) {
    if (n != 256 || schedule > 2) exit(1);
    take(batch, n);
    label(n);
}
static void release(size_t n) { (void)n; }
#endif

static uint64_t tick(void) {
#ifdef __APPLE__
    // Darwin's CLOCK_MONOTONIC rounds sub-microsecond batches to zero.
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(1);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
#endif
}

static uint64_t measure(size_t n, size_t repeats, unsigned schedule, unsigned side, size_t batches) {
    size_t count = n * repeats;
    memset(output, 0, used * repeats);
#if KIND == 9
    unsigned arg = schedule;
    int (*fn)(uint8_t *, unsigned, uint8_t *, size_t) = side ? candidate : reference;
#elif KIND >= 6
    size_t arg = n;
    int (*fn)(input_pair *, size_t, uint8_t *, size_t) = side ? candidate : reference;
#ifdef CHECK_FAILURES
    if (schedule) fn = side ? candidate_fail : reference_fail;
#else
    if (schedule) exit(1);
#endif
#else
    size_t arg = n;
    int (*fn)(graph *, size_t, uint8_t *, size_t) = side ? fitted : reference;
#endif
    uint64_t start = tick();
    int status = 0;
    for (size_t i = 0; i < batches; ++i) status |= fn(batch, arg, output, count);
    uint64_t finish = tick();
    if (status || finish < start) {
        fprintf(stderr, "invalid length, capacity or allocation trace on side %u\n", side);
        exit(1);
    }
    for (size_t r = 0; r < repeats && used; ++r) {
        if (memcmp(output + r * used, expected, used)) {
            fprintf(stderr, "unexpected output bytes on side %u, repeat %zu\n", side, r);
            exit(1);
        }
    }
    return (finish - start + batches / 2) / batches;
}

// Records use a zero case count as an explicit terminator. A zero repeat
// count denotes an untimed check. Other records include a JSON label.
int run_batches(const char *order) {
    size_t trials = strlen(order);
    if (!trials || trials > 65536 || trials % 2 || strspn(order, "01") != trials) return 1;
    for (;;) {
        size_t n = word();
        if (!n) return getchar() == EOF && !ferror(stdin) ? 0 : 1;
        if (n > MAX_CASES) return 1;
        unsigned schedule = word();
        used = 0;
        receive(n, schedule);
        size_t repeats = word();
        if (!repeats) {
            measure(n, 1, schedule, 0, 1);
            measure(n, 1, schedule, 1, 1);
        } else {
            char metadata[512];
            if (repeats > 65536 || used > MAX_BYTES / repeats ||
                !fgets(metadata, sizeof(metadata), stdin) || !strchr(metadata, '\n')) return 1;
            metadata[strcspn(metadata, "\n")] = 0;
            // An optimized forced failure can skip the whole reduction.
            // Time at least 512 such calls to clear the hardware tick and
            // normalize the elapsed time to one original batch.
            size_t count = n * repeats;
            size_t batches = !used && schedule && count < 512 ? (511 + count) / count : 1;
            printf("%s\t%zu\t%zu\t", metadata, count, batches);
            for (size_t i = 0; i < trials + 4; ++i) {
                unsigned first = i < 4 ? i % 2 : order[i - 4] - '0';
                uint64_t pair[2];
                pair[first] = measure(n, repeats, schedule, first, batches);
                pair[1 - first] = measure(n, repeats, schedule, 1 - first, batches);
                if (i >= 4) {
                    if (!pair[0] || !pair[1]) return 1;
                    printf("%s%llu,%llu", i == 4 ? "" : ",",
                           (unsigned long long)pair[0], (unsigned long long)pair[1]);
                }
            }
            putchar('\n');
        }
        release(n);
    }
}
