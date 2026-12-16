// Replay the public callers with the same chains as DispatchC.fixture.
// Search, replacement and removal execute the original C. Append supplies
// the requested grant. The drops log their arguments without freeing the
// static descriptors, even when a changed caller also returns the payload.
#define main store_entry
#include "process.c"
#undef main
#include <assert.h>

static uint8_t keys[] = {65, 69, 63, 67, 71, 75}, values[] = {11, 12, 2, 3, 4, 5};
static uint8_t query, incoming = 7, grant;
static mk_s4 table;
static mk_s6 entries[6];

static mk_vec_uint8_t one(uint8_t *p) {
    return (mk_vec_uint8_t){p, 1, 1};
}

// Stored keys and values have unique bytes in these chains. The query
// has separate storage even when a stored key has the same byte.
static int value(mk_vec_uint8_t v) {
    if (!v.len) {
        assert(!v.cap && !v.ptr);
        return -1;
    }
    assert(v.len == 1 && v.cap == 1 && v.ptr);
    return *v.ptr;
}

static mk_s5 setup(uint8_t key) {
    query = key;
    for (size_t i = 0; i < 6; ++i)
        entries[i] = (mk_s6){{one(&keys[i])}, one(&values[i])};
    table = mk_fn21();
    table.f0.data[1] = (mk_vec_mk_s6){entries, 2, 2};
    table.f0.data[3] = (mk_vec_mk_s6){entries + 2, 4, 4};
    return (mk_s5){one(&query)};
}

static mk_vec_uint8_t replace(mk_vec_mk_s6 *c, uint64_t i, mk_vec_uint8_t v) {
    assert(v.ptr == &incoming && i < c->len);
    printf(" replace %td %llu", c - table.f0.data, (unsigned long long)i);
    mk_s6 displaced = c->ptr[i];
    mk_vec_uint8_t old = mk_fn31(c, i, v);
    assert(old.ptr == displaced.f1.ptr && c->ptr[i].f1.ptr == v.ptr);
    assert(c->ptr[i].f0.f0.ptr == displaced.f0.f0.ptr);
    return old;
}

static mk_s6 erase(mk_vec_mk_s6 *c, uint64_t i) {
    assert(i < c->len);
    printf(" erase %td %llu", c - table.f0.data, (unsigned long long)i);
    mk_s6 displaced = c->ptr[i];
    mk_s6 old = mk_fn32(c, i);
    assert(old.f0.f0.ptr == displaced.f0.f0.ptr && old.f1.ptr == displaced.f1.ptr);
    return old;
}

static uint8_t append(mk_vec_mk_s6 *c, mk_s6 e) {
    assert(e.f0.f0.ptr == &query && e.f1.ptr == &incoming);
    printf(" append %td %u", c - table.f0.data, (unsigned)grant);
    return grant;
}

static void drop_pair(mk_s6 *e) {
    assert(e->f0.f0.ptr != &query);
    printf(" dropPair %d %d", value(e->f0.f0), value(e->f1));
}

static void drop_key(mk_s5 *k) {
    assert(k->f0.ptr == &query);
    printf(" dropKey %d", value(k->f0));
}

#define mk_fn31 replace
#define mk_fn32 erase
#define mk_fn29 append
#define mk_drop_mk_s5 drop_key
#define mk_drop_mk_s6 drop_pair

/* @BODIES@ */

static void reply(mk_opt_mk_vec_uint8_t old) {
    assert(old.tag <= 1);
    if (old.tag) printf(" prior %d\n", value(old.value));
    else puts(" absent");
}

static void insert_case(const char *name, mk_e8 (*fn)(mk_s4 *, mk_s5, mk_vec_uint8_t),
                        uint8_t key, uint8_t ok) {
    mk_s5 k = setup(key);
    printf("%s", name);
    grant = ok;
    mk_e8 result = fn(&table, k, one(&incoming));
    assert(result.tag <= 1);
    if (result.tag) puts(" error");
    else reply(result.u.v0.f0);
}

static void remove_case(const char *name, mk_opt_mk_vec_uint8_t (*fn)(mk_s4 *, mk_s5 *),
                        uint8_t key) {
    mk_s5 k = setup(key);
    printf("%s", name);
    reply(fn(&table, &k));
}

int main(void) {
/* @CASES@ */
    return 0;
}
