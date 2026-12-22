// The generated translation unit supplies the concrete record and vector types.
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

TREE *make_chain(const uint8_t *weights, size_t n) {
    TREE *nodes = calloc(n, sizeof *nodes);
    if (!nodes) return NULL;
    for (size_t i = 0; i < n; ++i) {
        nodes[i].f0 = weights[i];
        if (i + 1 < n) nodes[i].f1 = nodes + i + 1;
    }
    return nodes;
}

void release_chain(TREE *nodes) { free(nodes); }

#define BATCH(name, fn)                                                   \
int name(TREE *nodes, size_t rows, uint8_t *out, size_t calls) {           \
    for (size_t i = 0; i < calls; ++i) {                                  \
        __asm__ __volatile__("" : : "r"(nodes) : "memory");              \
        mk_vec_uint8_t v = fn(nodes);                                     \
        int bad = v.len != rows || v.len > v.cap || !v.ptr;               \
        if (!bad) memcpy(out, v.ptr, rows);                               \
        if (v.cap) free(v.ptr);                                           \
        if (bad) return 1;                                                \
        out += rows;                                                      \
    }                                                                     \
    return 0;                                                             \
}

BATCH(reference, TEACHER)
BATCH(fitted, PREVIEW)

struct probe {
    TREE *nodes;
    size_t rows;
    const uint8_t *expected;
    int failed;
};

static void *check(void *arg) {
    struct probe *p = arg;
    uint8_t *out = malloc(p->rows);
    p->failed = !out || reference(p->nodes, p->rows, out, 1) ||
                memcmp(out, p->expected, p->rows) ||
                fitted(p->nodes, p->rows, out, 1) ||
                memcmp(out, p->expected, p->rows);
    free(out);
    return NULL;
}

int small_stack(TREE *nodes, size_t rows, const uint8_t *expected, size_t bytes) {
    struct probe p = {nodes, rows, expected, 1};
    pthread_t thread;
    pthread_attr_t attr;
    if (pthread_attr_init(&attr)) return 1;
    int failed = pthread_attr_setstacksize(&attr, bytes) ||
                 pthread_create(&thread, &attr, check, &p);
    pthread_attr_destroy(&attr);
    if (failed) return 1;
    if (pthread_join(thread, NULL)) abort();
    return p.failed;
}
