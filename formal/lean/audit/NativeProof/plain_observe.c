// Included by the direct-table harness only. The original pointer,
// length and capacity words are untouched. Capture integers at the
// point of use, before a later allocation can reuse the address.
#include <inttypes.h>

_Static_assert(sizeof(mk_s4) == 96 && sizeof(mk_vec_mk_s6) == 24, "review table layout");
_Static_assert(sizeof(mk_s5) == 24 && sizeof(mk_s6) == 48, "review entry layout");
static FILE *plain_log;

static void plain_site(char kind) {
    // print_events resets event_count after each completed call.
    CHECK(inside && row >= 1 && row <= ROWS && plain_log);
    CHECK(fprintf(plain_log, "%c %zu %zu", kind, row, event_count) > 0);
}

static void plain_key(const mk_s5 *key) {
    const mk_vec_uint8_t *v = &key->f0;
    CHECK(fprintf(plain_log, " %" PRIuPTR " %" PRIuPTR " %" PRIu64 " %" PRIu64,
                  (uintptr_t)v, (uintptr_t)v->ptr, v->len, v->cap) > 0);
}

static void plain_begin(const mk_s4 *table, const mk_s5 *key) {
    CHECK(!plain_log);
    plain_log = fopen("plain.search", row == 1 ? "w" : "a");
    plain_site('T');
    CHECK(fprintf(plain_log, " %" PRIuPTR " %" PRIuPTR "\n",
                  (uintptr_t)table, (uintptr_t)key) > 0);
}

static void plain_hash(const mk_s5 *key) {
    plain_site('Q');
    plain_key(key);
    CHECK(fputc('\n', plain_log) != EOF);
}

static void plain_bucket(char kind, const mk_vec_mk_s6 *bucket, uint64_t operand) {
    plain_site(kind);
    CHECK(fprintf(plain_log, " %" PRIuPTR " %" PRIuPTR " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                  (uintptr_t)bucket, (uintptr_t)bucket->ptr, bucket->len, bucket->cap, operand) > 0);
}

static void plain_compare(const mk_s5 *stored, const mk_s5 *query) {
    plain_site('C');
    plain_key(stored);
    plain_key(query);
    CHECK(fputc('\n', plain_log) != EOF);
}

static void plain_load(const mk_s5 *key, uint64_t requested, uint64_t actual, uint8_t value) {
    plain_site('R');
    plain_key(key);
    CHECK(fprintf(plain_log, " %" PRIu64 " %" PRIu64 " %u\n",
                  requested, actual, (unsigned)value) > 0);
}

static void plain_result(mk_opt_uint64_t result) {
    plain_site('E');
    CHECK(fprintf(plain_log, " %u %" PRIu64 "\n", (unsigned)result.tag,
                  result.tag ? result.value : UINT64_C(0)) > 0);
    CHECK(fclose(plain_log) == 0);
    plain_log = NULL;
}
