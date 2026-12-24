/* Inserted just after lookup() in the pinned, isolated probe only.
 * Capture all live allocations on each side, including non-register
 * temporaries. Never call an allocator while logging a guarded event. */
enum action { CREATE_BLOCK, DROP_BLOCK, VECTOR_SLOT, INIT_BITS, CHECK_BITS, RESIZE_FROM, RESIZE_TO };
static uint64_t actions[8192][9];
static size_t action_count;
static bool during_step, inside_resize;

static void record_action(enum action op, const struct block *b, uint64_t a,
                          uint64_t c, uint64_t d, uint64_t e) {
    ensure(action_count < 8192, "transient trace bound");
    uint64_t event[] = {op, b->birth, b->base, b->size, b->gmp, a, c, d, e};
    memcpy(actions[action_count++], event, sizeof(event));
}
static void record_bits(void *ptr, int init) {
    ensure(!borrowed, "unexpected borrowed header");
    const struct block *b = lookup(ptr);
    if (init) {
        record_action(INIT_BITS, b, 0, 0, 0, 0);
        return;
    }
    mpz_srcptr p = ptr;
    const struct block *data = p->_mp_alloc ? lookup(p->_mp_d) : NULL;
    record_action(CHECK_BITS, b, p->_mp_alloc, (uint32_t)p->_mp_size,
                  data ? data->birth : 0, data ? data->base : 0);
}
static void record_table(const char *name) {
    FILE *file = fopen(name, "wbx");
    uint64_t prefix[] = {serial, live, allocations, retirements, resizes, indices, headers};
    ensure(file && fwrite(prefix,sizeof(prefix),1,file)==1, "allocation counters");
    for (size_t i = 0; i < SLOTS; ++i) {
        const struct block *b = &blocks[i];
        if (b->base) {
            uint64_t row[] = {b->birth, b->base, b->size, b->gmp};
            ensure(fwrite(row,sizeof(row),1,file)==1, "allocation row");
        }
    }
    ensure(!fclose(file), "allocation table close");
}
static void begin_transient(void) {
    record_table("before.bin");
    during_step = true;
}
static void end_transient(void) {
    during_step = false;
    record_table("after.bin");
    FILE *file = fopen("transient.bin","wbx");
    ensure(file && fwrite(actions,sizeof(*actions),action_count,file)==action_count && !fclose(file),
           "transient trace output");
}
