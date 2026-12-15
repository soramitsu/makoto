// Run a copy of the pinned destructor chain with two entry probes and a
// logging free. Even the sentinel, duplicate visits and spare entries in
// the changed programs refer to initialized, live objects throughout.
#define main store_entry
#include "process.c"
#undef main

_Static_assert(sizeof(mk_s6) == 48 && _Alignof(mk_s6) == 8, "table drop layout");

enum { BUCKETS = 4, SLOTS = 8 };
typedef struct {
    mk_s6 entries[BUCKETS][SLOTS];
    uint8_t payload[BUCKETS][SLOTS][2];
} Storage;
static Storage *storage;

static void identify(const void *p) {
    for (size_t i = 0; i < BUCKETS; ++i) {
        if (p == storage->entries[i]) {
            printf("B%zu", i);
            return;
        }
        for (size_t j = 0; j < SLOTS; ++j) {
            for (size_t k = 0; k < 2; ++k) {
                if (p == &storage->payload[i][j][k]) {
                    printf("%c%zu%zu", k ? 'V' : 'K', i, j);
                    return;
                }
            }
        }
    }
    fputs("unrecognized table drop target\n", stderr);
    exit(EXIT_FAILURE);
}

static void descriptor(mk_vec_uint8_t *x) {
    printf(" drop:");
    identify(x->ptr);
}

static void request(void *p, uint64_t size, uint64_t align) {
    printf(" release:");
    identify(p);
    printf("(%zu,%zu)", (size_t)size, (size_t)align);
}

static void observe_free(void *p) {
    printf(" free:");
    identify(p);
}

#define free observe_free
/* @BODIES@ */
#undef free

static void run(const char *label, void (*destroy)(mk_s4 *), mk_s4 table) {
    printf("%s", label);
    destroy(&table);
    putchar('\n');
}

int main(void) {
    storage = calloc(1, sizeof(*storage));
    if (!storage) return EXIT_FAILURE;
    mk_s4 mixed = mk_fn21(), retained = mk_fn21();
    size_t len[] = {1, 0, 0, 2}, cap[] = {2, 1, 0, 2};
    for (size_t i = 0; i < BUCKETS; ++i) {
        mk_s6 *chain = storage->entries[i];
        mixed.f0.data[i] = (mk_vec_mk_s6){chain, len[i], cap[i]};
        retained.f0.data[i] = (mk_vec_mk_s6){chain, 0, i == 1 ? 8 : 1};
        for (size_t j = 0; j < SLOTS; ++j) {
            uint8_t *bytes = storage->payload[i][j];
            bytes[0] = (uint8_t)(4 * j + i);
            bytes[1] = (uint8_t)(100 + 4 * j + i);
            chain[j].f0.f0 = (mk_vec_uint8_t){&bytes[0], 1, 1};
            // A descriptor callback is observable even without a release.
            size_t n = i == 3 && j == 0 ? 0 : 1;
            chain[j].f1 = (mk_vec_uint8_t){&bytes[1], n, n};
        }
    }
    run("fresh", original_mk_drop_mk_s4, mk_fn21());
    run("retained", original_mk_drop_mk_s4, retained);
/* @CALLS@ */
    free(storage);
    return 0;
}
