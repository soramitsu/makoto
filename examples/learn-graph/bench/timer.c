// Append after the existing ABI bridge. The Makoto workload writes a batch,
// a reference byte string per graph, and a final JSON metadata line. Only
// the two original C batch calls are timed. Compare outside the timer.
#undef main
#include <time.h>

enum { ROWS = 32, LIMIT = 4097 };
typedef struct {
    uint8_t x[LIMIT], y[LIMIT], gain[LIMIT], loss[LIMIT];
    uint32_t src[LIMIT], dst[LIMIT];
} storage;

static storage buffers[ROWS];
static graph cases[ROWS];

static int indices(uint32_t *out, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        int lo = getchar(), hi = getchar();
        if (lo < 0 || hi < 0) return 0;
        out[i] = (uint32_t)(lo + hi * 256);
    }
    return 1;
}

static int read_graph(size_t i, uint8_t *answer, size_t *size, int invalid) {
    unsigned a, b, m, n, g, l, root, bytes;
    if (scanf("%u%u%u%u%u%u%u%u", &a, &b, &m, &n, &g, &l, &root, &bytes) != 8 ||
        getchar() != '\n' || a > LIMIT || b > LIMIT || m > LIMIT || n > LIMIT ||
        g > LIMIT || l > LIMIT || bytes > 8200) return 0;
    storage *s = &buffers[i];
    if (fread(s->x, 1, a, stdin) != a || fread(s->y, 1, b, stdin) != b ||
        !indices(s->src, m) || !indices(s->dst, n) ||
        fread(s->gain, 1, g, stdin) != g || fread(s->loss, 1, l, stdin) != l ||
        fread(answer, 1, bytes, stdin) != bytes) return 0;
    *size = bytes;
#if defined(FILTER)
    cases[i] = (graph){{s->x,a}, {s->src,m}, {s->dst,n}, bytes};
#else
#if defined(SCALAR)
    cases[i] = (graph){{s->x,a}, {s->src,m}, {s->dst,n}, root};
#else
    cases[i] = (graph){{s->x,a}, {s->y,b}, {s->src,m}, {s->dst,n}, {s->gain,g}, {s->loss,l}, root};
#endif
    // The output span must agree with the compiled bridge, even if the
    // stream were truncated or supplied for a different output layout.
#if defined(VARIABLE)
    return bytes == 8 + (invalid ? 0 : a * sizeof(*((result_vec *)0)->ptr));
#elif defined(ALL_NODES)
    return bytes == 128;
#elif defined(ROOT)
    return bytes == 2;
#elif defined(SINGLE)
    return bytes == 64;
#else
    return bytes == 1;
#endif
#endif
    return 1;
}

static uint64_t now(void) {
#if defined(__APPLE__) && defined(_DARWIN_C_SOURCE)
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) abort();
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
#endif
}

static int measure(unsigned side, size_t n, size_t items, int invalid, uint8_t *out,
                   const uint8_t *answer, size_t size, uint64_t *elapsed) {
    memset(out, 0xa5, size);
    uint64_t start = now();
#if defined(VARIABLE)
    (side ? fitted : reference)(cases, n, invalid, out, items);
#elif defined(FILTER)
    if ((side ? fitted : reference)(cases, n, out, items)) return 0;
#elif defined(BENCH_PREVIEW)
    (side ? learned : reference)(cases, n, out, items);
#else
    (side ? fitted : reference)(cases, n, out, items);
#endif
    uint64_t finish = now();
    *elapsed = finish - start;
    return (invalid || finish > start) && !memcmp(answer, out, size);
}

int main(int argc, char **argv) {
    int invalid = argc == 1;
    if (!invalid && argc != 3) return 2;
    unsigned n, items;
    if (scanf("%u%u", &n, &items) != 2 || getchar() != '\n' || !n || n > ROWS ||
        items < n || items > 1048576 || items % n) return 1;
    uint8_t batch[ROWS * 8200];
    size_t used = 0;
    for (unsigned i = 0; i < n; ++i) {
        size_t bytes;
        if (!read_graph(i, batch + used, &bytes, invalid)) return 1;
        used += bytes;
    }
    char meta[512];
    if (!fgets(meta, sizeof meta, stdin) || getchar() != EOF || ferror(stdin)) return 1;
    size_t repeats = items / n;
    if (used > (1u << 24) / repeats) return 1;
    size_t size = used * repeats;
    uint8_t *answer = malloc(size + 1), *out = malloc(size + 1);
    if (!answer || !out) return 1;
    for (size_t i = 0; i < repeats; ++i) memcpy(answer + i * used, batch, used);
    FILE *pairs = invalid ? NULL : fopen(argv[2], "w");
    if (!invalid && !pairs) return 1;
    size_t warm = invalid ? 1 : 4, trials = invalid ? 0 : strlen(argv[1]);
    for (size_t i = 0; i < warm + trials; ++i) {
        unsigned first = i < warm ? i % 2 : (unsigned)(argv[1][i - warm] - '0');
        if (first > 1) return 1;
        uint64_t ns[2];
        for (unsigned j = 0; j < 2; ++j) {
            unsigned side = first ^ j;
            if (!measure(side, n, items, invalid, out, answer, size, &ns[side])) {
                fprintf(stderr, "wrong output, length or clock on side %u of %s", side, meta);
                return 1;
            }
        }
        if (i >= warm) {
            if (fprintf(pairs, "%llu,%llu\n", (unsigned long long)ns[0],
                        (unsigned long long)ns[1]) < 0) return 1;
        }
    }
    if (pairs && fclose(pairs)) return 1;
    free(answer);
    free(out);
    return fputs(meta, stdout) == EOF;
}
