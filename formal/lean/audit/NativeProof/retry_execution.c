// Replay the interpreter's operation inputs against generated process C.
// Only the entry name and the host allocator are intercepted. In particular,
// neither the expected result nor the expected store is sent to this program.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t row;
#define CHECK(x) do { if (!(x)) { \
    fprintf(stderr, "retry row %zu line %d: %s\n", row, __LINE__, #x); exit(1); \
} } while (0)

// Inputs are at most 32 bytes. A growing chain takes multiples of 48
// bytes. Only the history box can request exactly 72 bytes in these runs.
enum { PUT, DELETE, UNDO };
enum { MAX_BYTES = 32, BOX_BYTES = 72, LIMIT = 64 };
typedef struct { size_t count, data[LIMIT]; } List;
typedef struct {
    void *ptr;
    size_t size, serial, box, creator;
    int claimed;
} Block;

static Block blocks[LIMIT];
static size_t live, serial, boxes, op, refuse;
static List requests, added, freed, nodes, owners;

static void append(List *xs, size_t value) {
    CHECK(xs->count < LIMIT);
    xs->data[xs->count++] = value;
}

static void numbers(const List *xs) {
    putchar('[');
    for (size_t i = 0; i < xs->count; ++i) printf("%s%zu", i ? "," : "", xs->data[i]);
    putchar(']');
}

static void *allocate(size_t count, size_t size) {
    CHECK(count == 1 && size && size <= 4096 && live < LIMIT);
    CHECK(size <= MAX_BYTES || size == BOX_BYTES || size % 48 == 0);
    append(&requests, size);
    if (requests.count == refuse) return NULL;
    void *p = calloc(count, size);
    CHECK(p != NULL);
    // Both sequences advance only on successful allocations. An address
    // returned a second time acquires a new serial and, for a box, a new ID.
    size_t id = 0;
    if (size == BOX_BYTES) {
        CHECK(op == PUT || op == DELETE);
        id = ++boxes;
        append(&added, id);
    }
    blocks[live++] = (Block){p, size, ++serial, id, op, 0};
    return p;
}

static Block *block(void *ptr) {
    size_t i = 0;
    while (i < live && blocks[i].ptr != ptr) ++i;
    CHECK(i < live);
    return &blocks[i];
}

static void release(void *ptr) {
    Block *b = block(ptr);
    if (b->box) append(&freed, b->box);
    *b = blocks[--live];
    free(ptr);
}

#undef calloc
#undef free
#define calloc allocate
#define free release
#define main store_entry
#include "process.c"
#undef main
#undef free
#undef calloc

_Static_assert(sizeof(mk_s0) == BOX_BYTES && sizeof(mk_s6) == 48, "review store allocation sizes");

static Block *claim(void *ptr, size_t bytes) {
    Block *b = block(ptr);
    CHECK(!b->claimed && b->size == bytes);
    b->claimed = 1;
    append(&owners, b->serial);
    return b;
}

// Bulk copies reserve the exact length. Byte-by-byte construction doubles.
static void bytes(mk_vec_uint8_t xs, int bulk) {
    CHECK(xs.len <= MAX_BYTES);
    size_t cap = bulk || !xs.len ? xs.len : 1;
    while (cap < xs.len) cap *= 2;
    CHECK(xs.cap == cap && (xs.ptr != NULL) == (cap != 0));
    if (cap) claim(xs.ptr, cap);
    putchar('[');
    for (size_t i = 0; i < xs.len; ++i) printf("%s%u", i ? "," : "", (unsigned)xs.ptr[i]);
    putchar(']');
}

static void snapshot(const mk_s2 *store) {
    List prior = owners;
    List capacity = {0};
    owners.count = nodes.count = 0;
    printf(",\"buckets\":[");
    for (size_t i = 0; i < 4; ++i) {
        mk_vec_mk_s6 chain = store->f0.f0.data[i];
        CHECK(chain.len <= chain.cap && chain.cap <= LIMIT);
        CHECK((chain.ptr != NULL) == (chain.cap != 0));
        if (chain.cap) claim(chain.ptr, chain.cap * sizeof(mk_s6));
        append(&capacity, chain.cap);
        if (i) putchar(',');
        putchar('[');
        for (size_t j = 0; j < chain.len; ++j) {
            if (j) putchar(',');
            putchar('[');
            bytes(chain.ptr[j].f0.f0, 1);
            putchar(',');
            bytes(chain.ptr[j].f1, 0);
            putchar(']');
        }
        putchar(']');
    }
    printf("],\"capacity\":");
    numbers(&capacity);
    printf(",\"history\":[");
    for (mk_s0 *p = store->f1; p; p = p->f2) {
        Block *b = claim(p, sizeof(*p));
        CHECK(b->box && p->f1.tag <= 1);
        if (nodes.count) putchar(',');
        append(&nodes, b->box);
        putchar('[');
        bytes(p->f0.f0, 1);
        putchar(',');
        if (p->f1.tag) bytes(p->f1.value, b->creator == PUT);
        else printf("null");
        printf(",%zu]", (size_t)p->f3);
    }
    printf("],\"live_nodes\":");
    numbers(&nodes);
    // Every live block must be reachable exactly once. On refusal even
    // replacing storage with equal contents at the same address is wrong.
    CHECK(owners.count == live);
    for (size_t i = 0; i < live; ++i) {
        CHECK(blocks[i].claimed);
        blocks[i].claimed = 0;
    }
    if (refuse) {
        CHECK(prior.count == owners.count);
        for (size_t i = 0; i < owners.count; ++i) CHECK(owners.data[i] == prior.data[i]);
    }
}

static size_t number(void) {
    size_t x;
    CHECK(scanf("%zu", &x) == 1);
    return x;
}

static mk_slice_uint8_t input(uint8_t *storage) {
    size_t len = number();
    CHECK(len <= MAX_BYTES);
    for (size_t i = 0; i < len; ++i) {
        size_t x = number();
        CHECK(x <= 255);
        storage[i] = (uint8_t)x;
    }
    return (mk_slice_uint8_t){storage, len};
}

int main(int argc, char **argv) {
    CHECK(argc == 1 || (argc == 2 && strcmp(argv[1], "--clean") == 0));
    int clean = argc == 2;
    mk_s2 store = mk_fn11();
    CHECK(!live && !requests.count && !store.f1);
    size_t count = number();
    CHECK(count == (clean ? 23 : 83));
    for (row = 0; row < count; ++row) {
        op = number();
        refuse = number();
        CHECK(!clean || !refuse);
        uint8_t k[MAX_BYTES], v[MAX_BYTES];
        mk_slice_uint8_t key = input(k), value = input(v);
        CHECK(op <= UNDO && (op != UNDO || !key.len) && (op == PUT || !value.len));
        requests.count = added.count = freed.count = 0;
        uint32_t tag;
        const char *reply = "error";
        if (op == PUT) {
            tag = mk_fn13(&store, &key, &value).tag;
            if (!tag) reply = "put";
        } else {
            mk_e10 result = op == DELETE ? mk_fn14(&store, &key) : mk_fn15(&store);
            tag = result.tag;
            if (!tag) {
                CHECK(result.u.v0.f0 <= 1);
                reply = result.u.v0.f0 ? "yes" : "no";
            }
        }
        CHECK(tag == (refuse != 0) && (!refuse || requests.count == refuse));
        printf("{\"reply\":\"%s\",\"attempts\":%zu,\"requests\":", reply, requests.count);
        numbers(&requests);
        printf(",\"new_nodes\":");
        numbers(&added);
        printf(",\"freed_nodes\":");
        numbers(&freed);
        snapshot(&store);
        puts("}");
    }
    char extra;
    CHECK(scanf(" %c", &extra) == EOF && !ferror(stdin));
    CHECK(!nodes.count);
    // Every granted allocation receives one serial. In the retry run,
    // six extra history boxes are released by failed insertions.
    CHECK(serial == (clean ? 60 : 166) && boxes == (clean ? 11 : 17));
    mk_drop_mk_s2(&store);
    CHECK(!live);
    return 0;
}
