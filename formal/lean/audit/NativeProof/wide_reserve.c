// Include the release translation unchanged, except for observing its
// allocator and renaming the entry. Never grant a synthetic request.
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(ok) do { if (!(ok)) { fprintf(stderr, "wide check failed at %d: %s\n", __LINE__, #ok); exit(1); } } while (0)

static struct { void *ptr; size_t size; int claimed; } blocks[64];
static size_t live, attempts, refuse;
static const size_t *sizes;

static void *acquire(size_t size) {
    CHECK(size && size <= 4096 && live < 64);
    void *p = calloc(1, size);
    CHECK(p);
    blocks[live].ptr = p;
    blocks[live].size = size;
    blocks[live].claimed = 0;
    ++live;
    return p;
}

static size_t index_of(void *p) {
    size_t i = 0;
    while (i < live && blocks[i].ptr != p) ++i;
    CHECK(i < live);
    return i;
}

static void *allocate(size_t count, size_t size) {
    CHECK(count == 1 && size && size == sizes[attempts]);
    if (++attempts == refuse) return NULL;
    return acquire(size);
}

static void release(void *p) {
    size_t i = index_of(p);
    blocks[i] = blocks[--live];
    free(p);
}

// Check exact ownership at operation boundaries, including failed updates.
static void claim(void *p, size_t size) {
    size_t i = index_of(p);
    CHECK(!blocks[i].claimed && blocks[i].size == size);
    blocks[i].claimed = 1;
}

static void complete(void) {
    for (size_t i = 0; i < live; ++i) {
        CHECK(blocks[i].claimed);
        blocks[i].claimed = 0;
    }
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

_Static_assert(sizeof(mk_s6) == 48 && _Alignof(mk_s6) == 8 &&
               offsetof(mk_s6, f1) == 24, "review changed bucket entry");
_Static_assert(sizeof(mk_s0) == 72, "review changed history node");

// The Python reference uses mathematical integers to compute request bytes.
// For real 48-byte growth, fill even spare capacity with nonzero bytes.
static size_t growth(void) {
    uint64_t stride, len, cap, add, deny, success, after, request;
    size_t rows = 0;
    for (;;) {
        int fields = scanf("%"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64" %"SCNu64,
                           &stride, &len, &cap, &add, &deny, &success, &after, &request);
        if (fields == EOF) return rows;
        CHECK(fields == 8 && len <= cap && stride && deny <= 1);
        uint8_t sentinel = 0;
        uint8_t *old = &sentinel;
        if (!deny) {
            CHECK(stride == sizeof(mk_s6) && cap <= 16 && after <= 64);
            if (cap) old = acquire(cap * stride);
            for (size_t i = 0; i < cap * stride; ++i) old[i] = 1 + i % 251;
        }
        size_t expected[] = {request, 0};
        sizes = expected;
        attempts = 0;
        refuse = deny;
        uint64_t actual = cap;
        uint8_t ok = 2;
        uint8_t *out = mk_vec_grow(old, len, &actual, add, stride, _Alignof(mk_s6), &ok);
        CHECK(ok == success && actual == after && attempts == (request != 0));
        if (deny || !request) CHECK(out == old);
        if (!deny && after) {
            claim(out, after * stride);
            for (size_t i = 0; i < after * stride; ++i)
                CHECK(out[i] == (i < cap * stride ? 1 + i % 251 : 0));
            release(out);
        }
        CHECK(!live);
        ++rows;
    }
}

// All five one-byte keys hash to bucket 1. Strings of pairs encode key
// and value in bucket order or history order (oldest first). '?' means
// absent, '-' an empty vector. Other values carry a zero and a high byte.
static const struct {
    char op, key, value;
    const char *bucket, *history;
    size_t capacity, requests[8];
} steps[] = {
    {'p','a','A', "aA",         "a?",             1, {1,1,1,2,4,72,48}},
    {'p','e','E', "aAeE",       "a?e?",           2, {1,1,1,2,4,72,96}},
    {'p','i','I', "aAeEiI",     "a?e?i?",         4, {1,1,1,2,4,72,192}},
    {'p','m','-', "aAeEiIm-",   "a?e?i?m?",       4, {1,1,72}},
    {'p','q','Q', "aAeEiIm-qQ", "a?e?i?m?q?",     8, {1,1,1,2,4,72,384}},
    {'p','e','B', "aAeBiIm-qQ", "a?e?i?m?q?eE",   8, {1,1,1,2,4,3,72}},
    {'d','e', 0,  "aAiIm-qQ",   "a?e?i?m?q?eEeB", 8, {1,1,72}},
    {'u', 0,  0,  "aAiIm-qQeB", "a?e?i?m?q?eE",   8, {1,1,2,4}},
    {'u', 0,  0,  "aAiIm-qQeE", "a?e?i?m?q?",     8, {1,1,2,4}},
    {'u', 0,  0,  "aAiIm-eE",   "a?e?i?m?",       8, {1}},
    {'u', 0,  0,  "aAiIeE",     "a?e?i?",         8, {1}},
    {'u', 0,  0,  "aAeE",       "a?e?",           8, {1}},
    {'u', 0,  0,  "aA",         "a?",             8, {1}},
    {'u', 0,  0,  "",           "",               8, {1}},
    {'u', 0,  0,  "",           "",               8, {0}},
};

static void key_bytes(mk_s5 s, char key) {
    CHECK(s.f0.len == 1 && s.f0.cap == 1);
    claim(s.f0.ptr, 1);
    CHECK(*s.f0.ptr == (uint8_t)key);
}

static void payload(mk_vec_uint8_t v, char token, size_t capacity) {
    if (token == '-') {
        CHECK(!v.len && !v.cap && !v.ptr);
    } else {
        CHECK(v.len == 3 && v.cap == capacity);
        claim(v.ptr, capacity);
        CHECK(v.ptr[0] == 0 && v.ptr[1] == (uint8_t)token && v.ptr[2] == 255);
    }
}

static void check_store(mk_s2 *store, size_t count) {
    const char *pairs = count ? steps[count - 1].bucket : "";
    const char *saved = count ? steps[count - 1].history : "";
    for (size_t i = 0; i < 4; ++i) {
        mk_vec_mk_s6 b = store->f0.f0.data[i];
        if (i != 1 || !count) {
            CHECK(!b.ptr && !b.len && !b.cap);
            continue;
        }
        CHECK(b.cap == steps[count - 1].capacity && b.len == strlen(pairs) / 2);
        claim(b.ptr, 48 * b.cap);
        for (size_t j = 0; j < b.len; ++j) {
            key_bytes(b.ptr[j].f0, pairs[2*j]);
            payload(b.ptr[j].f1, pairs[2*j + 1], 4);
        }
    }
    mk_s0 *node = store->f1;
    for (size_t i = strlen(saved) / 2; i; --i) {
        claim(node, 72);
        CHECK(node->f3 == i - 1);
        key_bytes(node->f0, saved[2*i - 2]);
        char token = saved[2*i - 1];
        CHECK(node->f1.tag == (token != '?'));
        if (node->f1.tag) payload(node->f1.value, token, token == 'B' ? 4 : 3);
        node = node->f2;
    }
    CHECK(!node);
    complete();
}

static void apply(mk_s2 *store, size_t i, size_t failure) {
    uint8_t k = steps[i].key, data[] = {0, (uint8_t)steps[i].value, 255};
    mk_slice_uint8_t key = { &k, 1 }, value = { data, steps[i].value == '-' ? 0 : 3 };
    attempts = 0;
    refuse = failure;
    sizes = steps[i].requests;
    uint32_t tag;
    if (steps[i].op == 'p') {
        tag = mk_fn13(store, &key, &value).tag;
    } else {
        int changed = store->f1 != NULL;
        mk_e10 r = steps[i].op == 'd' ? mk_fn14(store, &key) : mk_fn15(store);
        tag = r.tag;
        if (!tag) CHECK(r.u.v0.f0 == changed);
    }
    CHECK(tag == (failure != 0));
    CHECK(failure ? attempts == failure : !sizes[attempts]);
    check_store(store, failure ? i : i + 1);
}

int main(void) {
    size_t rows = growth(), failures = 0;
    mk_s2 store = mk_fn11();
    check_store(&store, 0);
    for (size_t i = 0; i < sizeof steps / sizeof steps[0]; ++i) {
        // Refuse each successive attempt on the same store, then retry.
        for (size_t j = 0; steps[i].requests[j]; ++j) {
            apply(&store, i, j + 1);
            ++failures;
        }
        apply(&store, i, 0);
    }
    mk_drop_mk_s2(&store);
    CHECK(!live);
    printf("%zu %zu %zu\n", rows, sizeof steps / sizeof steps[0], failures);
    return 0;
}
