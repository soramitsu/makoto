// The argument is the truth value of the entire original C condition.
// In particular, the optional field in guard 7 is still short-circuited.
static int local_guard(unsigned site, int taken) {
    CHECK(row && row <= ROWS && (taken == 0 || taken == 1));
    transfer_open();
    CHECK(fprintf(transfer_log, "G %zu %zu %u %d", row, event_count, site, taken) > 0);
    transfer_close();
    return taken;
}
