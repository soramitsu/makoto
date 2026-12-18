// Each call wraps one operand of && or ||. The original expression
// computes truth once. The extra length samples are diagnostic.
static int lookup_predicate(size_t index, unsigned site, uint64_t stored,
                            uint64_t query, int truth) {
    CHECK(index < MAX_CHAIN && 1 <= site && site <= 3);
    CHECK(stored <= MAX_BYTES && query <= MAX_BYTES && (truth == 0 || truth == 1));
    lookup_site('P');
    CHECK(fprintf(lookup_log, " %zu %u %" PRIu64 " %" PRIu64 " %d\n",
                  index, site, stored, query, truth) > 0);
    return truth;
}
