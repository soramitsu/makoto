// Attached to emit-c's private translation unit after bench.c. The arena
// remains outside Makoto's public ABI. Makoto supplies complete fixtures
// including answers, even for the untimed exhaustive sweeps.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void require(int ok, const char *what) {
    if (!ok) {
        fprintf(stderr, "tree benchmark failed: %s\n", what);
        exit(1);
    }
}

static void take(void *dst, size_t n) {
    require(fread(dst, 1, n, stdin) == n, "missing fixture bytes");
}

static size_t word(void) {
    uint8_t b[4];
    take(b, 4);
    return b[0] + ((size_t)b[1] << 8) + ((size_t)b[2] << 16) + ((size_t)b[3] << 24);
}

static uint64_t now_ns(void) {
    struct timespec ts;
#ifdef CLOCK_UPTIME_RAW
    // Darwin's CLOCK_MONOTONIC has microsecond granularity. Four early
    // exits can finish in less than a microsecond.
    require(clock_gettime(CLOCK_UPTIME_RAW, &ts) == 0, "clock");
#else
    require(clock_gettime(CLOCK_MONOTONIC, &ts) == 0, "clock");
#endif
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

#if KIND == 12
static size_t clip_total(const uint8_t *data, size_t width) {
    size_t sum = 0;
    for (size_t i = 0; i < width; i++) sum += data[i];
    return sum > 255 ? 255 : sum;
}
#endif

static void batch(size_t width, const char *order) {
    size_t cases = word(), balanced = word(), timed = word();
    require(width <= 262144 && cases && cases <= 256 && width * cases <= 4194304 &&
            balanced <= 1 && timed <= 1, "bad batch shape");
    uint8_t *values = malloc(width * cases * 2), *expected = malloc(1);
    size_t rows[512], bytes = 0, max_rows = 0, empty = 0;
    require(values && expected, "input storage");

    if (timed) printf("{\"width\":%zu,\"cases\":%zu,\"balanced\":%zu,\"contexts\":[",
                      width, cases, balanced);
    for (size_t i = 0; i < cases; i++) {
        size_t x = (KIND <= 2 ? i : 2 * i) * width;
        size_t y = x + (KIND <= 2 ? cases : 1) * width;
        take(values + x, width);
        take(values + y, width);
#if KIND == 12
        if (timed) printf("%s[%zu,%zu]", i ? "," : "",
                          clip_total(values+x, width), clip_total(values+y, width));
#endif
        rows[cases + i] = word();
        size_t n = word();
#if KIND <= 2
        require(n == 1, "score length");
#elif KIND <= 5
        require(n == output_bytes(width), "node output length");
#elif KIND == 13
        require(cases == 1 && n <= 524289, "tick length");
#else
        require(n % 2 == 0 && n <= 1048576, "sequence length");
#endif
        rows[i] = KIND == 13 ? n : n / 2;
        if (rows[i] > max_rows) max_rows = rows[i];
        empty += rows[i] == 0;
        expected = realloc(expected, bytes + n + 1);
        require(expected != NULL, "answer storage");
        take(expected + bytes, n);
        bytes += n;
    }

#if KIND == 13
    TREE *trees = make_chain(values, width);
#else
    TREE *trees = make_trees(values, width, cases, balanced);
#endif
    free(values);
    require(trees != NULL, "tree arena");
#if KIND == 13
    if (timed) require(!small_stack(trees, rows[0], expected, 65536), "chain stack probe");
#elif KIND >= 6
    if (timed) require(!small_stack_check(trees, width, cases, rows, expected, 65536), "sequence stack probe");
#elif KIND >= 3
    if (timed) require(!small_stack_check(trees, width, cases, expected, 65536), "node stack probe");
#endif
    size_t total = KIND == 13 ? bytes : bytes / 2;
    size_t budget = KIND == 1 ? 524288 : KIND == 2 ? 262144 : KIND == 13 ? 131072 : 65536;
    size_t repeats = timed ? budget / (cases * width + (KIND >= 7 ? total : 0)) : 1;
    if (!repeats) repeats = 1;
    size_t calls = cases * repeats;
    require(bytes <= (SIZE_MAX - 1) / repeats, "output size overflow");
    uint8_t *outputs[] = {malloc(bytes * repeats + 1), malloc(bytes * repeats + 1)};
    require(outputs[0] && outputs[1], "output storage");
    if (timed) printf("],\"items\":%zu,\"repetitions\":%zu,\"steps\":%zu,"
                      "\"output_rows\":%zu,\"max_output_rows\":%zu,\"empty_outputs\":%zu,"
                      "\"raw\":[", calls, repeats, rows[cases], total, max_rows, empty);

    // Four warmup pairs followed by the shared balanced order.
    size_t pairs = timed ? 4 + strlen(order) : 1;
    for (size_t pair = 0; pair < pairs; pair++) {
        uint64_t elapsed[2];
        for (int k = 0; k < 2; k++) {
            int side = k ^ (pair < 4 ? (int)(pair % 2) : order[pair - 4] - '0');
            uint8_t *out = outputs[side];
            int bad = 0;
            uint64_t start = now_ns();
#if KIND == 13
            bad = (side ? fitted : reference)(trees, rows[0], out, calls);
#elif KIND >= 6
            bad = (side ? fitted : reference)(trees, width, cases, rows, out, calls);
#elif KIND >= 3
            bad = (side ? fitted : reference)(trees, width, cases, out, calls);
#else
            (side ? fitted : reference)(trees, width, cases, out, calls);
#endif
            elapsed[side] = now_ns() - start;
            require(!bad, "invalid vector length or allocation");
            for (size_t i = 0; i < repeats; i++)
                require(!memcmp(expected, out + bytes * i, bytes),
                        side ? "fitted output differs from oracle" : "teacher differs from oracle");
        }
        if (pair >= 4) printf("%s%llu,%llu", pair == 4 ? "" : ",",
                              (unsigned long long)elapsed[0], (unsigned long long)elapsed[1]);
    }
    if (timed) puts("]}");
    free(outputs[0]);
    free(outputs[1]);
    free(expected);
#if KIND == 13
    release_chain(trees);
#else
    release_trees(trees);
#endif
}

int main(int argc, char **argv) {
    require(argc == 2 && argv[1][0] && strspn(argv[1], "01") == strlen(argv[1]), "trial order");
#if KIND <= 2
    require(!small_stack_check(262144, 65536), "endpoint stack probe");
#endif
    size_t width;
    while ((width = word())) batch(width, argv[1]);
    require(getchar() == EOF && !ferror(stdin), "trailing input");
    return 0;
}
