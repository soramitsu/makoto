// Private adapter for the existing vectorizable C entry points. Input order,
// keys, requests and reference outputs come from the Makoto workload. All
// parsing, comparison, warmup accounting and reporting stay outside the timer.
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { domain_size = 65536, pixels = 16 * domain_size, requests = 32768, key_count = 65535 };
static unsigned char first_side[65536];
static unsigned trials;
static uint64_t next_input(void) {
    uint64_t value;
    if (scanf("%" SCNu64, &value) != 1) exit(2);
    return value;
}

static uint64_t now_ns(void) {
#ifdef __APPLE__
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
#else
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(2);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
#endif
}

typedef void (*batch_fn)(unsigned side, void *output, size_t count);
static void measure(batch_fn call, const void *expected, size_t count, size_t width) {
    size_t bytes = count * width;
    void *saved = malloc(bytes);
    void *out[2] = {malloc(bytes), malloc(bytes)};
    if (!saved || !out[0] || !out[1]) exit(2);
    size_t exact = 0, worst = 0;
    if (count == pixels) {
        call(1, saved, domain_size);
        for (size_t j = 0; j < domain_size; ++j) {
            int teacher = width == 1 ? ((const uint8_t *)expected)[j] : ((const uint16_t *)expected)[j];
            int preview = width == 1 ? ((uint8_t *)saved)[j] : ((uint16_t *)saved)[j];
            size_t error = abs(teacher - preview);
            if (error == 0) ++exact;
            if (error > worst) worst = error;
        }
        for (size_t j = domain_size; j < count; j += domain_size)
            memcpy((uint8_t *)saved + j * width, saved, domain_size * width);
    } else {
        memcpy(saved, expected, bytes);
    }
    printf("%zu %zu ", worst, exact);
    for (unsigned pair = 0; pair < trials + 4; ++pair) {
        unsigned first = pair < 4 ? pair % 2 : first_side[pair - 4];
        uint64_t ns[2];
        for (unsigned turn = 0; turn < 2; ++turn) {
            unsigned side = turn ^ first;
            uint64_t start = now_ns();
            call(side, out[side], count);
            ns[side] = now_ns() - start;
            if (memcmp(out[side], side ? saved : expected, bytes)) {
                fprintf(stderr, "Incorrect native batch for side %u\n", side);
                exit(1);
            }
        }
        if (pair >= 4) printf("%s%" PRIu64 ",%" PRIu64, pair == 4 ? "" : ",", ns[0], ns[1]);
    }
    putchar('\n');
    free(saved);
    free(out[0]);
    free(out[1]);
}

#define REPEAT(data) for (size_t j = domain_size; j < pixels; j += domain_size) \
    memcpy(data + j, data, domain_size * sizeof *data)

#ifdef PHOTOMETRY
static uint8_t red[pixels], green[pixels], bands[pixels], distances[pixels];
static uint16_t scores[pixels], calibrated[pixels];
#define BRIDGE(module) static void run_##module(unsigned side, void *out, size_t n) { \
    (side ? fitted_##module : reference_##module)(red, green, out, n); \
}
BRIDGE(exposure)
BRIDGE(contrast)
BRIDGE(meter)
BRIDGE(calibration)

static void run_batches(void) {
    for (size_t i = 0; i < domain_size; ++i) {
        red[i] = next_input();
        green[i] = next_input();
        bands[i] = next_input();
        distances[i] = next_input();
        scores[i] = next_input();
        calibrated[i] = next_input();
    }
    REPEAT(red);
    REPEAT(green);
    REPEAT(bands);
    REPEAT(distances);
    REPEAT(scores);
    REPEAT(calibrated);
    measure(run_exposure, bands, pixels, 1);
    measure(run_contrast, distances, pixels, 1);
    measure(run_meter, scores, pixels, 2);
    measure(run_calibration, calibrated, pixels, 2);
}
#else
static uint16_t channel[pixels];
static uint8_t tone_answer[pixels];
static uint32_t keys[key_count], queries[requests];
static uint64_t answers[requests];
static void tones(unsigned side, void *out, size_t n) {
    (side ? fitted_tone : reference_tone)(channel, out, n);
}
static void lookup(unsigned side, void *out, size_t n) {
    (side ? fitted_index : reference_index)(keys, key_count, queries, out, n);
}
static void run_batches(void) {
    for (size_t i = 0; i < 8; ++i) {
        size_t n = next_input();
        if (n > key_count) exit(2);
        for (size_t j = 0; j < n; ++j) keys[j] = next_input();
        uint32_t query = next_input();
        uint64_t expected = next_input(), actual;
        for (unsigned side = 0; side < 2; ++side) {
            (side ? fitted_index : reference_index)(keys, n, &query, &actual, 1);
            if (actual != expected) exit(1);
        }
    }
    for (size_t i = 0; i < domain_size; ++i) {
        channel[i] = next_input();
        tone_answer[i] = next_input();
    }
    REPEAT(channel);
    REPEAT(tone_answer);
    measure(tones, tone_answer, pixels, 1);
    for (size_t row = 0; row < 4; ++row) {
        for (size_t j = 0; j < key_count; ++j) keys[j] = next_input();
        for (size_t j = 0; j < requests; ++j) {
            queries[j] = next_input();
            answers[j] = next_input();
        }
        measure(lookup, answers, requests, 8);
    }
}
#endif

int main(void) {
    uint64_t pairs = next_input();
    if (pairs < 2 || pairs > sizeof first_side || pairs % 2 != 0) return 2;
    trials = pairs;
    for (unsigned j = 0; j < trials; ++j) {
        uint64_t side = next_input();
        if (side > 1) return 2;
        first_side[j] = side;
    }
    run_batches();
    uint64_t extra;
    return scanf("%" SCNu64, &extra) == EOF ? 0 : 2;
}
