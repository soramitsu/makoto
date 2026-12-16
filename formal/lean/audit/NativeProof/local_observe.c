// Included after the transfer observer in a disposable direct-table build.
// Read only the vector or pair at the named site. Never load the enclosing
// option or enum as bytes, or revisit a released allocation.
static void local_sample(unsigned site, const void *p, size_t n) {
    CHECK(p && (n == 24 || n == 48) && row && row <= ROWS);
    transfer_open();
    CHECK(fprintf(transfer_log, "L %zu %zu %u %" PRIuPTR " %zu ",
                  row, event_count, site, (uintptr_t)p, n) > 0);
    transfer_hex(p, n);
    transfer_close();
}
