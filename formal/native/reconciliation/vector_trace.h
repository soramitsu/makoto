/* Included only by the retail trace adapter. All addresses are modeled
 * physical addresses. Trace only during Sail steps, never during preload
 * or inspection. One invocation per process in a private working directory. */
static FILE *trace_pc;
static uint64_t objects[13][2], accesses[14][2];
static unsigned char *touched[13];
static size_t count;
static bool publish_result;

static FILE *open_trace(const char *name) {
#ifdef MAKOTO_SAIL_CONTINUOUS
    extern unsigned trace_index;
    char path[64];
    int n = snprintf(path, sizeof(path), "%u/%s", trace_index, name);
    require_ok(n > 0 && (size_t)n < sizeof(path), "trace filename");
    return fopen(path, "wbx");
#else
    return fopen(name, "wbx");
#endif
}

static void trace_begin(uint64_t spans[][2], size_t inputs, uint64_t stop) {
    require_ok(inputs == 5 || inputs == 13, "wrong trace shape");
    count = inputs;
    publish_result = stop == 0x340000000ULL;
    for (size_t i=0; i<count; ++i) {
        objects[i][0] = spans[i][0];
        objects[i][1] = spans[i][1];
        touched[i] = calloc(spans[i][1], 1);
        require_ok(touched[i] != NULL, "trace allocation");
    }
    trace_pc = open_trace("pc.bin");
    require_ok(trace_pc != NULL, "cannot create PC trace");
}

static void trace_instruction(uint64_t pc) {
    uint64_t offset = pc-objects[4][0];
    require_ok(offset+4 <= objects[4][1] && offset <= UINT32_MAX, "outside linked code");
    uint32_t word = (uint32_t)offset;
    require_ok(fwrite(&word, sizeof(word), 1, trace_pc) == 1, "short PC trace");
}

/* Called from the two byte primitives of the pinned runtime. */
void trace_access(uint64_t address, bool writing) {
    if (!trace_pc) return;
    if (address-table < 4096) {
        require_ok(!writing && address-table >= 32 && address-table < 128,
                   "unexpected page table access");
        ++accesses[13][0];
        return;
    }
    for (size_t i=0; i<count; ++i) {
        uint64_t offset = address-objects[i][0];
        if (offset >= objects[i][1]) continue;
        require_ok(!writing || i == 0 || (i == 1 && publish_result), "unexpected write");
        ++accesses[i][writing];
        touched[i][offset] |= writing ? 2 : 1;
        return;
    }
    fprintf(stderr, "Sail access outside trace objects at %#llx (write=%d)\n", address, writing);
    exit(1);
}

static void trace_finish(void) {
    require_ok(!fclose(trace_pc), "PC trace close");
    trace_pc = NULL;
    FILE *f = open_trace("memory.bin");
    require_ok(f != NULL && fwrite(accesses, 1, sizeof(accesses), f) == sizeof(accesses),
               "access counts");
    for (size_t i=0; i<count; ++i) {
        size_t n = objects[i][1];
        require_ok(fwrite(touched[i], 1, n, f) == n, "memory footprint");
        free(touched[i]);
    }
    require_ok(!fclose(f), "memory trace close");
}
