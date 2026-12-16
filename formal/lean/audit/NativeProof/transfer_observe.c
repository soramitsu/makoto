// Included only in a disposable copy of the generated table functions.
// Record the original bytes before the operation. In particular, reading
// the source after an overlapping memmove can give different bytes.
#include <inttypes.h>

static FILE *transfer_log;
static size_t transfer_tick, transfer_width;

static void transfer_hex(const void *data, size_t n) {
    const unsigned char *p = data;
    static const char alphabet[] = "0123456789abcdef";
    char buf[2 * sizeof(mk_s6) * MAX_CHAIN + 1];
    CHECK(n <= sizeof(mk_s6) * MAX_CHAIN);
    for (size_t i = 0; i < n; ++i) {
        buf[2*i] = alphabet[p[i] >> 4];
        buf[2*i+1] = alphabet[p[i] & 15];
    }
    buf[2*n] = 0;
    CHECK(fputs(n ? buf : "-", transfer_log) >= 0);
}

static void transfer_open(void) {
    CHECK(!transfer_log && row && row <= ROWS + 1);
    transfer_log = fopen("transfer.log", "a");
    CHECK(transfer_log);
}

static void transfer_close(void) {
    CHECK(fputc('\n', transfer_log) != EOF);
    CHECK(fclose(transfer_log) == 0);
    transfer_log = NULL;
}

static void transfer_search(void) {
    transfer_open();
    CHECK(fprintf(transfer_log, "S %zu %zu", row, event_count) > 0);
    transfer_close();
}

static void transfer_begin(unsigned kind, const void *src, size_t n) {
    CHECK(inside && row <= ROWS && src);
    transfer_open();
    transfer_tick = event_count;
    transfer_width = n;
    CHECK(fprintf(transfer_log, "T %zu %zu %u %" PRIuPTR " %zu ",
                  row, transfer_tick, kind, (uintptr_t)src, n) > 0);
    transfer_hex(src, n);
}

static void transfer_end(const void *dst) {
    CHECK(transfer_log && transfer_tick == event_count && dst);
    CHECK(fprintf(transfer_log, " %" PRIuPTR " ", (uintptr_t)dst) > 0);
    transfer_hex(dst, transfer_width);
    transfer_close();
}

// Use the operands passed to libc, including one-past pointers on empty moves.
static void *transfer_copy(unsigned kind, void *dst, const void *src, size_t n) {
    transfer_begin(kind, src, n);
    void *result = kind == 0 ? memcpy(dst, src, n) : memmove(dst, src, n);
    transfer_end(dst);
    return result;
}

static void transfer_free(unsigned site, void *p, uint64_t extent, uint64_t alignment) {
    transfer_open();
    CHECK(fprintf(transfer_log, "F %zu %zu %u %" PRIuPTR " %" PRIu64 " %" PRIu64,
                  row, event_count, site, (uintptr_t)p, extent, alignment) > 0);
    transfer_close();
}
