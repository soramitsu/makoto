// Included by table_cases.c only for the lifetime audit. Read identities
// through actual pointers while live, independently of the predicted owners.
typedef struct {
    size_t id;
    int during_call, payload;
} Drop;

static Drop drops[LIMIT];
static size_t ndrops;

static void record_release(const Block *b) {
    CHECK(ndrops < LIMIT);
    CHECK(b->size <= MAX_BYTES || b->size % sizeof(mk_s6) == 0);
    drops[ndrops++] = (Drop){b->id, inside, b->size <= MAX_BYTES};
}

static size_t owner_of(mk_vec_uint8_t v) {
    if (!v.cap) {
        CHECK(!v.len && !v.ptr);
        return 0;
    }
    Block *b = find(v.ptr);
    CHECK(v.len <= v.cap && v.cap == b->size && b->size <= MAX_BYTES);
    return b->id;
}

static void record_inputs(mk_vec_uint8_t key, size_t insert, mk_vec_uint8_t value) {
    CHECK(!ndrops);
    fprintf(stderr, "{\"key\":%zu,\"value\":", owner_of(key));
    if (insert) fprintf(stderr, "%zu", owner_of(value));
    else fputs("null", stderr);
}

static void record_reply(uint32_t error, mk_opt_mk_vec_uint8_t old) {
    fprintf(stderr, ",\"request\":%zu,\"grant\":%zu,\"error\":%s,\"previous\":",
            request, bucket_id, error ? "true" : "false");
    if (old.tag) fprintf(stderr, "%zu", owner_of(old.value));
    else fputs("null", stderr);
}

// Use separate arrays for payload and bucket frees. Growth and discarding
// an input cannot coincide. Preserve the complete interleaving at cleanup.
static void release_ids(int during_call, int payload) {
    int first = 1;
    fputc('[', stderr);
    for (size_t j = 0; j < ndrops; ++j) {
        Drop d = drops[j];
        if (d.during_call != during_call || (payload >= 0 && d.payload != payload)) continue;
        fprintf(stderr, "%s%zu", first ? "" : ",", d.id);
        first = 0;
    }
    fputc(']', stderr);
}

static void record_snapshot(const mk_s4 *table) {
    for (size_t j = 0; j < ndrops; ++j) CHECK(drops[j].during_call || drops[j].payload);
    fputs(",\"inside\":", stderr);
    release_ids(1, 1);
    fputs(",\"caller\":", stderr);
    release_ids(0, 1);
    fputs(",\"retired\":", stderr);
    release_ids(1, 0);
    ndrops = 0;
    fputs(",\"buckets\":[", stderr);
    for (size_t i = 0; i < 4; ++i) {
        mk_vec_mk_s6 c = table->f0.data[i];
        if (i) fputc(',', stderr);
        fputc('[', stderr);
        for (size_t j = 0; j < c.len; ++j) {
            const mk_s6 *e = &c.ptr[j];
            fprintf(stderr, "%s[%zu,%zu]", j ? "," : "", owner_of(e->f0.f0), owner_of(e->f1));
        }
        fputc(']', stderr);
    }
    fputs("],\"storage\":[", stderr);
    for (size_t i = 0; i < 4; ++i) {
        mk_vec_mk_s6 c = table->f0.data[i];
        size_t id = c.cap ? find(c.ptr)->id : 0;
        fprintf(stderr, "%s%zu", i ? "," : "", id);
    }
    fputs("]}\n", stderr);
}

static void record_cleanup(void) {
    for (size_t j = 0; j < ndrops; ++j) CHECK(!drops[j].during_call);
    fputs("{\"cleanup\":", stderr);
    release_ids(0, -1);
    fputs(",\"payload_cleanup\":", stderr);
    release_ids(0, 1);
    fputs("}\n", stderr);
}
