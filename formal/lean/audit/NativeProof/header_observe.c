// In a disposable copy of the linked helpers, share the transfer log so
// two actions between the same pair of allocator events remain ordered.
_Static_assert(sizeof(mk_s4) == 96, "table layout");
_Static_assert(sizeof(uintptr_t) == sizeof(uint64_t), "header address width");

static void header_image(char phase, const mk_s4 *table) {
    transfer_open();
    CHECK(fprintf(transfer_log, "%c %zu %zu %" PRIuPTR " ",
                  phase, row, event_count, (uintptr_t)table) > 0);
    transfer_hex(table, sizeof(*table));
    transfer_close();
}

// The old allocation may already be gone when mk_vec_grow updates cap.
// Observe only the assigned word. Do not load the enclosing header here.
static void header_word(unsigned site, const void *field, uint64_t value, unsigned ok) {
    CHECK(inside && field);
    transfer_open();
    CHECK(fprintf(transfer_log, "W %zu %zu %u %" PRIuPTR " %" PRIu64 " %u",
                  row, event_count, site, (uintptr_t)field, value, ok) > 0);
    transfer_close();
}
