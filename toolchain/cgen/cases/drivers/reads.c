/* mk_reads counts the loads from the slice beside the two streams. Its allocation
 * has exactly the length of the slice. An empty one still has one readable byte,
 * which the loop loads when a caller breaks its contract. */
int main(void) {
    enum { COUNT = 40, START = 5 };
    uint8_t page[2 * COUNT];
    for (int kind = 0; kind < 2; kind++) {
        const uint64_t last = kind ? START + COUNT : START + 1;
        const uint64_t lengths[] = {0, last - 1, last};
        for (int l = 0; l < 3; l++) for (uint64_t at = 0; at <= COUNT; at += 4) {
            memset(page, 7, sizeof page);
            if (at < COUNT) page[COUNT + at] = 9;
            uint8_t *data = calloc(lengths[l] ? lengths[l] : 1, 1);
            mk_slice_uint8_t p = {page, sizeof page}, z = {data, lengths[l]};
            mk_reads = 0;
            const uint64_t result = (kind ? ADVANCING : FIXED)(&p, &z, 0, COUNT, COUNT, START);
            const uint64_t loads = at + 1 < COUNT ? at + 1 : COUNT;
            if (result != (at < COUNT ? at : 1000 + COUNT)) return 1;
            if (l < 2 ? mk_reads != loads : mk_reads > 2) return 2;
            free(data);
        }
    }
    return 0;
}
