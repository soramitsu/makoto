// The final table cleanup is outside the 35 direct calls.
static int local_limit(unsigned site, uint64_t left, uint64_t right, int taken) {
    if (row <= ROWS) {
        CHECK(row && (taken == 0 || taken == 1));
        transfer_open();
        CHECK(fprintf(transfer_log, "D %zu %zu %u %" PRIu64 " %" PRIu64 " %d",
                      row, event_count, site, left, right, taken) > 0);
        transfer_close();
    }
    return taken;
}
