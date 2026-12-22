// Attached to the generated release translation unit. The fixture owns the
// complete tree arena. Both functions receive a shared reference to its root.
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

TREE *make_trees(const uint8_t *values, size_t width, size_t count, int balanced) {
    if (!width || !count || width > SIZE_MAX / 2 / count) return NULL;
    TREE *forest = calloc(count * width, sizeof(TREE));
    if (!forest) return NULL;
    for (size_t k = 0; k < count; ++k) {
        TREE *row = forest + k * width;
        for (size_t i = 0; i < width; ++i) {
            row[i].f0 = values[(2*k)*width + i];
            row[i].f1 = values[(2*k + 1)*width + i];
            if (balanced) {
                if (2*i + 1 < width) row[i].f2 = &row[2*i + 1];
                if (2*i + 2 < width) row[i].f3 = &row[2*i + 2];
            } else if (i + 1 < width) {
                if ((i + k) % 2) row[i].f2 = &row[i + 1];
                else row[i].f3 = &row[i + 1];
            }
        }
    }
    return forest;
}

void release_trees(TREE *forest) { free(forest); }

#if defined(ROOT_PAIR)
static size_t output_bytes(size_t width) { (void)width; return 2; }
static int store(mk_a2_uint8_t value, uint8_t *out, size_t width) {
    (void)width;
    memcpy(out, value.data, 2);
    return 0;
}
#else
#if defined(NODE_PAIRS)
typedef mk_vec_mk_a2_uint8_t output_vector;
_Static_assert(sizeof(mk_a2_uint8_t) == 2, "contiguous byte pairs");
#else
typedef mk_vec_uint8_t output_vector;
#endif

static size_t output_bytes(size_t width) {
    return width * sizeof(((output_vector *)0)->ptr[0]);
}

static int store(output_vector value, uint8_t *out, size_t width) {
    int invalid = !value.ptr || value.len != width || value.cap < value.len;
    if (!invalid) memcpy(out, value.ptr, output_bytes(width));
    // Standalone emit-c uses the C allocator. Byte rows have no destructor,
    // and an empty vector with no capacity can carry a sentinel pointer.
    if (value.cap) free(value.ptr);
    return invalid;
}
#endif

#define BATCH(name, evaluate)                                                      \
int name(TREE *trees, size_t width, size_t cases, uint8_t *out, size_t n) {         \
    for (size_t i = 0; i < n; ++i) {                                               \
        __asm__ __volatile__("" : : "r"(trees) : "memory");                         \
        if (store(evaluate(&trees[(i % cases)*width]), out, width)) return 1;      \
        out += output_bytes(width);                                                \
    }                                                                              \
    return 0;                                                                      \
}

BATCH(reference, TEACHER)
BATCH(fitted, PREVIEW)

// Run both implementations on a small stack and check every output before
// timing. Keep the comparison buffer and all tree nodes on the heap.
struct stack_probe {
    TREE *forest;
    size_t width, cases;
    const uint8_t *expected;
    int result;
};

static void *probe_trees(void *arg) {
    struct stack_probe *p = arg;
    size_t bytes = p->cases * output_bytes(p->width);
    uint8_t *out = malloc(bytes);
    if (!out) { p->result = 1; return NULL; }
    if (reference(p->forest, p->width, p->cases, out, p->cases)
            || memcmp(out, p->expected, bytes)) p->result = 2;
    else if (fitted(p->forest, p->width, p->cases, out, p->cases)
            || memcmp(out, p->expected, bytes)) p->result = 3;
    free(out);
    return NULL;
}

int small_stack_check(TREE *trees, size_t width, size_t cases,
                      const uint8_t *expected, size_t stack_bytes) {
    struct stack_probe p = {trees, width, cases, expected, 0};
    pthread_attr_t attrs;
    pthread_t worker;
    if (pthread_attr_init(&attrs)) return 4;
    int error = pthread_attr_setstacksize(&attrs, stack_bytes)
                || pthread_create(&worker, &attrs, probe_trees, &p);
    pthread_attr_destroy(&attrs);
    if (error) return 5;
    if (pthread_join(worker, NULL)) abort();
    return p.result;
}
