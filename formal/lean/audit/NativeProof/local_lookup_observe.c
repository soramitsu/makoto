// Included immediately before main in a temporary table harness. These
// observations finish before the generated function takes ownership.
#include <inttypes.h>

static FILE *lookup_log;

static void lookup_site(char tag) {
    CHECK(!inside && row && row <= ROWS && lookup_log);
    // The shared transfer file fixes each lookup event relative to
    // the entry image and the generated call, even at a shared tick.
    transfer_open();
    CHECK(fprintf(transfer_log, "U %zu %zu %c", row, event_count, tag) > 0);
    transfer_close();
    CHECK(fprintf(lookup_log, "%c %zu %zu", tag, row, event_count) > 0);
}

static void lookup_vector(const mk_vec_uint8_t *v) {
    CHECK(v->len <= MAX_BYTES && v->len == v->cap && (!v->len || v->ptr));
    CHECK(fprintf(lookup_log, " %" PRIuPTR " %" PRIuPTR " %" PRIu64 " %" PRIu64,
                  (uintptr_t)v, (uintptr_t)v->ptr, v->len, v->cap) > 0);
}

static void lookup_begin(const mk_vec_uint8_t *v) {
    CHECK(!lookup_log);
    lookup_log = fopen("lookup.log", row == 1 ? "w" : "a");
    lookup_site('Q');
    lookup_vector(v);
    CHECK(fputc('\n', lookup_log) != EOF);
}

// Read the operand once. The assignment completes before the new slot
// is appended to this record, including when the byte is zero.
static uint8_t lookup_read(size_t i, const uint8_t *p) {
    uint8_t byte = *p;
    lookup_site('H');
    CHECK(fprintf(lookup_log, " %zu %" PRIuPTR " %u", i, (uintptr_t)p, (unsigned)byte) > 0);
    return byte;
}

static void lookup_hash(size_t slot) {
    CHECK(fprintf(lookup_log, " %zu\n", slot) > 0);
}

static mk_vec_mk_s6 lookup_bucket(const mk_vec_mk_s6 *v) {
    lookup_site('B');
    CHECK(fprintf(lookup_log, " %" PRIuPTR " %" PRIuPTR " %" PRIu64 " %" PRIu64 "\n",
                  (uintptr_t)v, (uintptr_t)v->ptr, v->len, v->cap) > 0);
    return *v;
}

static mk_vec_uint8_t lookup_candidate(size_t at, const mk_vec_uint8_t *v) {
    lookup_site('K');
    CHECK(fprintf(lookup_log, " %zu", at) > 0);
    lookup_vector(v);
    // These bytes identify the candidate even if its length alone will
    // exclude it. They are separate from the comparison below.
    for (size_t i = 0; i < v->len; ++i)
        CHECK(fprintf(lookup_log, " %u", (unsigned)v->ptr[i]) > 0);
    CHECK(fputc('\n', lookup_log) != EOF);
    return *v;
}

static int lookup_compare(const uint8_t *left, const uint8_t *right, size_t n) {
    CHECK(left && right && n && n <= MAX_BYTES);
    int result = memcmp(left, right, n);
    lookup_site('C');
    CHECK(fprintf(lookup_log, " %" PRIuPTR " %" PRIuPTR " %zu %d\n",
                  (uintptr_t)left, (uintptr_t)right, n, result ? 1 : 2) > 0);
    return result;
}

static void lookup_end(size_t slot, const Chain *c, size_t at, int hit, int grows, size_t next_cap) {
    CHECK(slot < 4 && c == &owners[slot]);
    lookup_site('E');
    CHECK(fprintf(lookup_log, " %zu %zu %zu %zu %d %d %zu\n",
                  slot, c->len, c->cap, at, hit, grows, next_cap) > 0);
    CHECK(fclose(lookup_log) == 0);
    lookup_log = NULL;
}
