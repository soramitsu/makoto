// Included before the generated allocation helpers in the instrumented
// direct table only. The length and origin share the former length word.
// Both fit for this bounded fixture. The pointer itself is unchanged.
_Static_assert(offsetof(mk_vec_uint8_t, origin) == 12 && offsetof(mk_vec_mk_s6, origin) == 12,
               "review shadow descriptor layout");
_Static_assert(MAX_BYTES <= UINT32_MAX && MAX_CHAIN <= UINT32_MAX, "review length bound");

static unsigned control;
static size_t reads, probes, appends, copies, replacements, removals, shifts;

static void begin_observation(int argc, char **argv) {
    if (argc == 1) return;
    CHECK(argc == 2 && strlen(argv[1]) == 1 && '1' <= argv[1][0] && argv[1][0] <= '7');
    control = argv[1][0] - '0';
}

// The controls require the first failure at the operation under test.
// Reporting a later failure at a snapshot would miss a skipped check.
static _Noreturn void bad_origin(const char *site, size_t origin, const char *reason) {
    fprintf(stderr, "table call %zu at %s, origin %zu: %s\n", row, site, origin, reason);
    exit(1);
}

// Look up the *carried serial*. Searching by address here would silently
// rebind a stale tag to the next occupant of the same allocation slot.
static void shadow_live(size_t origin, const void *p, size_t bytes, const char *site) {
    if (!bytes) {
        if (origin || p) bad_origin(site, origin, "expected empty");
        return;
    }
    size_t pos = 0;
    while (pos < live && blocks[pos].id != origin) ++pos;
    if (pos == live) bad_origin(site, origin, "not live");
    if (blocks[pos].ptr != p) bad_origin(site, origin, "wrong base");
    if (blocks[pos].size != bytes) bad_origin(site, origin, "wrong extent");
}

static void shadow_payload(mk_vec_uint8_t v, const char *site) {
    CHECK(v.len == v.cap && v.cap <= MAX_BYTES);
    shadow_live(v.origin, v.ptr, v.cap, site);
}

static void shadow_entry(mk_s6 e, const char *site) {
    shadow_payload(e.f0.f0, site);
    shadow_payload(e.f1, site);
}

static void shadow_bucket(mk_vec_mk_s6 c, const char *site) {
    CHECK(c.len <= c.cap && c.cap <= MAX_CHAIN);
    shadow_live(c.origin, c.ptr, c.cap * sizeof(mk_s6), site);
}

// Two different live allocations can also contain identical bytes.
// Check which operand mk_fn33 is about to read, in execution order.
typedef struct { size_t call, owner, index; } KeyRead;
static const KeyRead expected_reads[] = {
#include "key_reads.inc"
};
static const size_t read_count = sizeof(expected_reads) / sizeof(expected_reads[0]);

static void key_read(mk_vec_uint8_t v, size_t index) {
    shadow_payload(v, "key read");
    CHECK(index < v.len && reads < read_count);
    KeyRead expected = expected_reads[reads];
    CHECK(row == expected.call && index == expected.index);
    if (v.origin != expected.owner) bad_origin("key read", v.origin, "unexpected owner");
    ++reads;
}

static mk_s5 *stored_key(mk_s5 *stored, mk_s5 *query) {
    if (control != 7 || row != 16) return stored;
    shadow_payload(stored->f0, "stored operand");
    shadow_payload(query->f0, "query operand");
    CHECK(stored->f0.origin == 11 && query->f0.origin == 29);
    CHECK(stored->f0.len == 1 && query->f0.len == 1 && *stored->f0.ptr == *query->f0.ptr);
    return query;
}

// Keep only integers from the rejected key, never a dangling pointer.
// Require an actual collision in pointer bits, extent and contents before
// injecting a stale origin into a subsequent read, copy or cleanup.
static uintptr_t rejected_address;
static uint32_t rejected_origin;
static uint8_t rejected_byte;

static void stale(mk_vec_uint8_t *v) {
    shadow_payload(*v, "before stale substitution");
    CHECK(rejected_origin == 9 && v->origin == 11);
    CHECK(v->len == 1 && (uintptr_t)v->ptr == rejected_address && *v->ptr == rejected_byte);
    v->origin = rejected_origin;
}

static void incoming_key(mk_vec_uint8_t *v) {
    shadow_payload(*v, "incoming key");
    if (row == 7) {
        CHECK(v->len == 1 && v->origin == 9);
        rejected_address = (uintptr_t)v->ptr;
        rejected_origin = v->origin;
        rejected_byte = *v->ptr;
    }
    if (control == 1 && row == 8) stale(v);
}

static void dropping_payload(mk_vec_uint8_t *v) {
    if (control == 2 && v->origin == 11) stale(v);
    shadow_payload(*v, "payload drop");
    releasing = v->origin;
}

static void before_growth(mk_vec_mk_s6 c) {
    shadow_bucket(c, "growth input");
    CHECK(!bucket_id);
    releasing = c.origin;
}

// Change tags on checked sources only. The generated memcpy, memmove or
// assignment itself must carry the altered tag to the destination.
static void before_copy(void *q, void *p, size_t old_size, size_t new_size) {
    shadow_live(releasing, p, old_size, "old allocation");
    shadow_live(bucket_id, q, new_size, "new allocation");
    CHECK(old_size <= new_size && !(old_size % sizeof(mk_s6)));
    if (control == 3 && row == 10) {
        CHECK(old_size == sizeof(mk_s6));
        mk_s6 *src = p;
        stale(&src[0].f0.f0);
    }
}

static void after_copy(mk_s6 *q, size_t old_size) {
    for (size_t i = 0; i < old_size / sizeof(mk_s6); ++i) {
        shadow_entry(q[i], "copy destination");
        ++copies;
    }
}

static void after_growth(mk_vec_mk_s6 *c) {
    // Only a fresh allocation supplies a new origin. On refusal and
    // spare-capacity paths the original tag stays with the pointer.
    if (bucket_id && !(control == 4 && row == 10)) c->origin = bucket_id;
    shadow_bucket(*c, "growth result");
    releasing = 0;
}

static void before_move(mk_vec_mk_s6 c, size_t at) {
    if (control == 5 && row == 22) {
        CHECK(at + 2 < c.len);
        mk_s6 *src = &c.ptr[at + 1];
        shadow_entry(src[0], "move source");
        shadow_entry(src[1], "move source");
        CHECK(src[0].f0.f0.origin == 22 && src[1].f0.f0.origin == 26);
        src[0].f0.f0.origin = src[1].f0.f0.origin;
    }
}

static void after_move(mk_vec_mk_s6 c, size_t at) {
    for (size_t i = at; i < c.len; ++i) {
        shadow_entry(c.ptr[i], "move destination");
        ++shifts;
    }
    ++removals;
}

static void before_replace(mk_vec_uint8_t *next, mk_vec_uint8_t previous) {
    shadow_payload(previous, "previous value");
    shadow_payload(*next, "replacement source");
    if (control == 6 && row == 16) {
        CHECK(!next->origin && previous.origin == 12);
        next->origin = previous.origin;
    }
}

static void finish_observation(size_t count) {
    CHECK(!control);
    CHECK(reads == read_count || expected_reads[reads].call > count);
    if (count == ROWS) {
        FILE *f = fopen("counts", "w");
        CHECK(f);
        CHECK(fprintf(f, "%zu %zu %zu %zu %zu %zu %zu\n", reads, probes, appends, copies,
                      replacements, removals, shifts) > 0);
        CHECK(!fclose(f));
    }
}
