// The release translation unit and the internal TREE, TEACHER and PREVIEW
// identifiers come from the checked package. Only shared references enter
// the two functions. The fixture owns all nodes until both batches finish.
TREE *make_trees(const uint8_t *values, size_t width, size_t count, int balanced) {
    if (!width || !count || width > SIZE_MAX / count) return NULL;
    TREE *forest = calloc(count * width, sizeof(TREE));
    if (!forest) return NULL;
    for (size_t k = 0; k < count; ++k) {
        TREE *row = forest + k * width;
        for (size_t j = 0; j < width; ++j) {
            row[j].f0 = values[k * width + j];
            if (balanced) {
                if (2*j + 1 < width) row[j].f1 = &row[2*j + 1];
                if (2*j + 2 < width) row[j].f2 = &row[2*j + 2];
            } else if (j + 1 < width) {
                if ((j + k) % 2) row[j].f1 = &row[j + 1];
                else row[j].f2 = &row[j + 1];
            }
        }
    }
    return forest;
}

void release_trees(TREE *trees) { free(trees); }

#define RUN_BATCH(name, evaluate)                                              \
void name(TREE *trees, size_t width, size_t cases, uint8_t *out, size_t n) {   \
    for (size_t i = 0; i < n; ++i) {                                          \
        __asm__ __volatile__("" : : "r"(trees) : "memory");                    \
        out[i] = evaluate(&trees[(i % cases) * width]);                        \
    }                                                                         \
}

RUN_BATCH(reference, TEACHER)
RUN_BATCH(fitted, PREVIEW)

// Keep thread creation and stack checks out of the throughput measurement.
// An endpoint-only reading exposes a cutoff at any shallower depth.
#include <pthread.h>
struct probe {
    TREE *root;
    uint8_t teacher, prediction;
};

static void *probe_fold(void *arg) {
    struct probe *p = arg;
    p->prediction = PREVIEW(p->root);
    p->teacher = TEACHER(p->root);
    return NULL;
}

int small_stack_check(size_t width, size_t stack_bytes) {
    uint8_t *values = calloc(width, sizeof(*values));
    if (!values || !width) { free(values); return 1; }
    values[width - 1] = 137;
    struct probe p = {make_trees(values, width, 1, 0), 0, 0};
    free(values);
    if (!p.root) return 1;
    pthread_t worker;
    pthread_attr_t attrs;
    if (pthread_attr_init(&attrs)) { free(p.root); return 2; }
    int error = pthread_attr_setstacksize(&attrs, stack_bytes) ||
                pthread_create(&worker, &attrs, probe_fold, &p);
    pthread_attr_destroy(&attrs);
    if (!error && pthread_join(worker, NULL)) abort();
    free(p.root);
    return error ? 3 : (p.teacher == 137 && p.prediction == 137 ? 0 : 4);
}
