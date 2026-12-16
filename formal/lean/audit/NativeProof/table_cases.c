// Drive the public HashMap functions directly. Only commands and incoming
// bytes are supplied by the caller. Every result is observed here.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { ROWS = 35, MAX_BYTES = 8, MAX_CHAIN = 8, LIMIT = 80 };
static size_t row;
#define CHECK(x) do { if (!(x)) { \
    fprintf(stderr, "table call %zu line %d: %s\n", row, __LINE__, #x); exit(1); \
} } while (0)

// A reused address gets a new ID. Empty vectors have no buffer and ID 0.
typedef struct {
    void *ptr;
    size_t size, id;
    unsigned char original[MAX_BYTES];
    int claimed;
} Block;

static Block blocks[LIMIT];
static size_t live, serial, request, refused_at, bucket_id;
static int inside;

#ifdef CAPTURE_ARENA
#include "arena_observe.c"
#endif

static Block *fresh(size_t size) {
    CHECK(size && live < LIMIT);
#ifdef REUSE_ARENA
    void *p = slot_alloc(size, serial + 1);
#else
    void *p = calloc(1, size);
#endif
    CHECK(p);
    Block *b = &blocks[live++];
    *b = (Block){.ptr = p, .size = size, .id = ++serial};
#ifdef CAPTURE_ARENA
    capture_event('A', b);
#endif
    return b;
}

static Block *find(void *ptr) {
    size_t i = 0;
    while (i < live && blocks[i].ptr != ptr) ++i;
    CHECK(i < live);
    return &blocks[i];
}

// The tested operations can allocate only one bucket buffer per call.
static void *allocate(size_t count, size_t size) {
    CHECK(inside && count == 1 && !request && size && size <= 48 * MAX_CHAIN);
    request = size;
    if (refused_at == 1) return NULL;
    Block *b = fresh(size);
    bucket_id = b->id;
    return b->ptr;
}

#ifdef CAPTURE_PAYLOADS
static void record_release(const Block *b);
#endif

static void release(void *ptr) {
    Block *b = find(ptr);
#ifdef CAPTURE_PAYLOADS
    record_release(b);
#endif
#ifdef CAPTURE_ARENA
    capture_event('F', b);
#endif
#ifdef REUSE_ARENA
    slot_release(b);
#endif
    *b = blocks[--live];
#ifndef REUSE_ARENA
    free(ptr);
#endif
}

#undef calloc
#undef free
#define calloc allocate
#ifdef CAPTURE_ARENA
// The generated helpers discard size and alignment before calling
// libc. Capture the in-scope parameters at the two free sites.
// mk_heap_free shadows size, mk_heap_realloc shadows old_size.
enum { size = 0, old_size = 0 };
static void checked_release(void *p, uint64_t extent, uint64_t alignment) {
    const Block *b = find(p);
    CHECK(extent == b->size);
    CHECK(alignment == (b->size <= MAX_BYTES ? _Alignof(uint8_t) : _Alignof(uint64_t)));
    release(p);
}
#define free(p) checked_release((p), size + old_size, align)
#else
#define free release
#endif
#define main store_entry
#include "process.c"
#undef main
#undef free
#undef calloc

_Static_assert(sizeof(mk_s6) == 48, "review the table entry stride");
_Static_assert(sizeof(uintptr_t) == 8 && offsetof(mk_s6, f1) == 24, "review the descriptor pair");
#ifdef CAPTURE_ARENA
_Static_assert(_Alignof(mk_s6) == _Alignof(uint64_t), "review the release alignment");
#endif
#ifdef REUSE_ARENA
_Static_assert(SLOT_BYTES % _Alignof(mk_s6) == 0, "review bucket alignment");
#endif

// Compare the live object representation to the three little-endian
// words used by TableABI. Never turn a decoded integer into a pointer.
static uint64_t little(const unsigned char *raw) {
    uint64_t word = 0;
    for (size_t i = 0; i < 8; ++i) word |= (uint64_t)raw[i] << (8 * i);
    return word;
}

static void descriptor(const unsigned char *raw, mk_vec_uint8_t v) {
    CHECK(little(raw) == (uintptr_t)v.ptr);
    CHECK(little(raw + 8) == v.len);
    CHECK(little(raw + 16) == v.cap);
#ifdef CAPTURE_ARENA_FIELDS
    capture_field(raw);
#endif
#ifdef CAPTURE_TABLE_DESCRIPTORS
    fprintf(stderr, "%zu %llu ", row, (unsigned long long)(uintptr_t)v.ptr);
    for (size_t i = 0; i < 24; ++i) fprintf(stderr, "%02x", (unsigned)raw[i]);
    fputc('\n', stderr);
#endif
}

static size_t descriptors;

static size_t number(void) {
    size_t n;
    CHECK(scanf("%zu", &n) == 1);
    return n;
}

// Input ownership is registered but never consumes a failure index.
static mk_vec_uint8_t input(size_t *id) {
    size_t n = number();
    CHECK(!inside && n <= MAX_BYTES);
    if (!n) {
        *id = 0;
        return (mk_vec_uint8_t){0};
    }
    Block *b = fresh(n);
    for (size_t i = 0; i < n; ++i) {
        size_t x = number();
        CHECK(x <= 255);
        b->original[i] = (unsigned char)x;
    }
    memcpy(b->ptr, b->original, n);
    *id = b->id;
    return (mk_vec_uint8_t){b->ptr, n, n};
}

static Block *claim(void *ptr, size_t size, size_t id) {
    Block *b = find(ptr);
    CHECK(!b->claimed && b->id == id && b->size == size);
    b->claimed = 1;
    return b;
}

static void check_bytes(mk_vec_uint8_t v, size_t id) {
    CHECK(v.len <= MAX_BYTES && v.cap == v.len);
    if (!id) {
        CHECK(!v.len && !v.ptr);
        return;
    }
    Block *b = claim(v.ptr, v.len, id);
    CHECK(!memcmp(v.ptr, b->original, v.len));
}

static void bytes(mk_vec_uint8_t v, size_t id) {
    check_bytes(v, id);
    putchar('[');
    for (size_t i = 0; i < v.len; ++i) printf("%s%u", i ? "," : "", (unsigned)v.ptr[i]);
    putchar(']');
}

#ifdef CAPTURE_PAYLOADS
#include "payload_observe.c"
#endif

// Predict transfers of existing buffers from the pre-call matches.
// Replacing keeps the old key. Removing shifts all following identities.
typedef struct { size_t key, value; } Entry;
typedef struct {
    size_t id, len, cap;
    Entry entries[MAX_CHAIN];
} Chain;
static Chain owners[4];

static void snapshot(const mk_s4 *table) {
    printf(",\"buckets\":[");
    for (size_t i = 0; i < 4; ++i) {
        mk_vec_mk_s6 c = table->f0.data[i];
        Chain *want = &owners[i];
        CHECK(c.len == want->len && c.cap == want->cap);
        if (c.cap) claim(c.ptr, c.cap * sizeof(mk_s6), want->id);
        else CHECK(!c.ptr);
        if (i) putchar(',');
        putchar('[');
        for (size_t j = 0; j < c.len; ++j) {
            const unsigned char *raw = (const unsigned char *)&c.ptr[j];
            descriptor(raw, c.ptr[j].f0.f0);
            descriptor(raw + 24, c.ptr[j].f1);
            descriptors += 2;
            if (j) putchar(',');
            putchar('[');
            bytes(c.ptr[j].f0.f0, want->entries[j].key);
            putchar(',');
            bytes(c.ptr[j].f1, want->entries[j].value);
            putchar(']');
        }
        putchar(']');
    }
    printf("],\"capacity\":[");
    for (size_t i = 0; i < 4; ++i) printf("%s%zu", i ? "," : "", (size_t)table->f0.data[i].cap);
    printf("]}\n");
    // The caller already released its borrowed query and returned value.
    for (size_t i = 0; i < live; ++i) {
        CHECK(blocks[i].claimed);
        blocks[i].claimed = 0;
    }
}

int main(void) {
#ifdef REUSE_ARENA
    start_arena();
#endif
    mk_s4 table = mk_fn21();
    const size_t count = number();
#ifdef CAPTURE_PAYLOADS
    CHECK(count <= ROWS && !live);
#else
    CHECK(count == ROWS && !live);
#endif
    for (row = 1; row <= count; ++row) {
        size_t insert = number();
        refused_at = number();
        CHECK(insert <= 1 && refused_at <= 2);
        Entry incoming = {0};
        mk_s5 key = {input(&incoming.key)};
        mk_vec_uint8_t value = {0};
        if (insert) value = input(&incoming.value);
#ifdef CAPTURE_PAYLOADS
        record_inputs(key.f0, insert, value);
#endif

        size_t slot = 0;
        for (size_t i = 0; i < key.f0.len; ++i) slot = (3 * slot + key.f0.ptr[i]) % 4;
        Chain *c = &owners[slot];
        const mk_vec_mk_s6 before = table.f0.data[slot];
        CHECK(before.len == c->len && before.cap == c->cap);
        size_t at = 0;
        while (at < c->len) {
            mk_vec_uint8_t k = before.ptr[at].f0.f0;
            if (k.len == key.f0.len && (!k.len || !memcmp(k.ptr, key.f0.ptr, k.len))) break;
            ++at;
        }
        int hit = at < c->len;
        int grows = insert && !hit && c->len == c->cap;
        size_t next_cap = grows ? (c->cap ? 2 * c->cap : 1) : c->cap;
        CHECK(next_cap <= MAX_CHAIN);
        request = bucket_id = 0;
        mk_opt_mk_vec_uint8_t old = {0};
        uint32_t error = 0;
        inside = 1;
        if (insert) {
            mk_e8 r = mk_fn22(&table, key, value);
            error = r.tag;
            if (!error) old = r.u.v0.f0;
        } else {
            old = mk_fn24(&table, &key);
        }
        inside = 0;
        CHECK(request == (grows ? next_cap * sizeof(mk_s6) : 0));
        CHECK(error == (uint32_t)(grows && refused_at == 1));
        CHECK(old.tag == hit);
#ifdef CAPTURE_PAYLOADS
        record_reply(error, old);
#endif
        if (!insert) {
            check_bytes(key.f0, incoming.key);
            mk_drop_mk_s5(&key);
        }
        printf("{\"attempts\":%d,\"requests\":[", request != 0);
        if (request) printf("%zu", request);
        printf("],\"reply\":\"%s\",\"previous\":", error ? "error" : "ok");
        if (hit) {
            bytes(old.value, c->entries[at].value);
            mk_drop_mk_vec_uint8_t(&old.value);
            if (insert) c->entries[at].value = incoming.value;
            else {
                --c->len;
                for (; at < c->len; ++at) c->entries[at] = c->entries[at + 1];
            }
        } else {
            printf("null");
            if (insert && !error) {
                if (grows) {
                    c->id = bucket_id;
                    c->cap = next_cap;
                }
                c->entries[c->len++] = incoming;
            }
        }
        snapshot(&table);
#ifdef CAPTURE_PAYLOADS
        record_snapshot(&table);
#endif
#ifdef CAPTURE_ARENA
        print_events();
#endif
#ifdef CAPTURE_ARENA_FIELDS
        print_fields();
#endif
    }
    char extra;
    CHECK(scanf(" %c", &extra) == EOF && !ferror(stdin));
    if (count == ROWS) CHECK(descriptors == 306);
    mk_drop_mk_s4(&table);
    CHECK(!live);
#ifdef CAPTURE_PAYLOADS
    record_cleanup();
#endif
#ifdef CAPTURE_ARENA
    print_events();
#endif
#ifdef REUSE_ARENA
    finish_arena();
#endif
    return 0;
}
