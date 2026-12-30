/* Host adapter for the Unicorn C API. The Makoto program supplies the
 * maps, register image, memory ranges and execution bounds and checks
 * both responses. FDs 3/4 carry Sail requests/replies, FD 5 is the report. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unicorn/unicorn.h>

static void require(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "%s\n", message);
        exit(1);
    }
}

static void check(uc_err error) {
    if (error != UC_ERR_OK) require(0, uc_strerror(error));
}

static void send_bytes(FILE *out, const void *data, size_t size) {
    require(fwrite(data, 1, size, out) == size, "short bridge write");
}

static void flush(FILE *out) {
    require(fflush(out) == 0, "bridge flush failed");
}

static void copy_bytes(FILE *in, FILE *out, size_t size) {
    unsigned char bytes[65536];
    while (size) {
        size_t n = size < sizeof bytes ? size : sizeof bytes;
        require(fread(bytes, 1, n, in) == n, "short emulator reply");
        send_bytes(out, bytes, n);
        size -= n;
    }
}

/* PC, 31 general registers, SP, flags and 32 double-width registers.
 * X29 and X30 are not adjacent to X28 in Unicorn's enumeration. */
static void registers(uc_engine *cpu, uint64_t bank[98], int write, const uint64_t *mask) {
    int names[66] = {UC_ARM64_REG_PC};
    for (int i = 0; i < 29; ++i) names[1+i] = UC_ARM64_REG_X0+i;
    names[30] = UC_ARM64_REG_X29;
    names[31] = UC_ARM64_REG_X30;
    names[32] = UC_ARM64_REG_SP;
    names[33] = UC_ARM64_REG_NZCV;
    for (int i = 0; i < 32; ++i) names[34+i] = UC_ARM64_REG_Q0+i;
    void *values[66];
    int count = 0;
    for (int i = 0; i < 66; ++i) {
        if (mask && !(mask[i/64] >> (i%64) & 1)) continue;
        names[count] = names[i];
        values[count++] = bank + (i < 34 ? i : 34+2*(i-34));
    }
    if (write) check(uc_reg_write_batch(cpu, names, values, count));
    else check(uc_reg_read_batch(cpu, names, values, count));
}

/* A watchpoint names a code address, a bound, and a list of reads
 * from fixed addresses, registers or in-memory pointers. No assertion
 * about the observed state is made by the adapter. */
struct watch {
    uint64_t *spec;
    size_t count, used;
    unsigned char *samples;
};

static void sample(uc_engine *cpu, uint64_t address, uint32_t size, void *context) {
    struct watch *watch = context;
    uint64_t *spec = watch->spec;
    (void)address;
    (void)size;
    if (++watch->count > spec[1]) {
        check(uc_emu_stop(cpu));
        return;
    }
    uint64_t bank[98] = {0};
    registers(cpu, bank, 0, NULL);
    memcpy(watch->samples + watch->used, bank, sizeof bank);
    watch->used += sizeof bank;
    for (size_t i = 0; i < spec[2]; ++i) {
        uint64_t *row = spec + 3 + 3*i;
        uint64_t p = row[1];
        if (row[0] == 1) p = bank[p];
        if (row[0] == 2) check(uc_mem_read(cpu, p, &p, 8));
        check(uc_mem_read(cpu, p, watch->samples + watch->used, row[2]));
        watch->used += row[2];
    }
}

static size_t install_watch(uc_engine *cpu, struct watch *watch, uint64_t *spec, size_t n) {
    require(n >= 24 && spec[1] <= 128 && spec[2] <= 128 &&
            24 + spec[2]*24 <= n, "invalid watch table");
    size_t width = 784;
    for (size_t i = 0; i < spec[2]; ++i) {
        uint64_t *row = spec + 3 + 3*i;
        require(row[0] <= 2 && (row[0] != 1 || row[1] < 34) && row[2] <= 4096,
                "invalid watched range");
        width += row[2];
    }
    watch->spec = spec;
    watch->samples = malloc(width * spec[1]);
    require(watch->samples != NULL, "no space for observations");
    uc_hook hook;
    check(uc_hook_add(cpu, &hook, UC_HOOK_CODE, (void *)sample, watch, spec[0], spec[0]));
    return 24 + 24*spec[2];
}

/* Optional ordered observations. The driver owns the allowed memory
 * regions and checks the exact order, including redundant stores. */
struct store_log {
    uint64_t *spans;
    size_t count, capacity;
};

static void record_store(uc_engine *cpu, uc_mem_type access, uint64_t address,
                         int size, int64_t value, void *context) {
    (void)cpu;
    (void)access;
    (void)value;
    struct store_log *log = context;
    if (log->count == log->capacity) {
        require(log->capacity < 4194304, "store observation limit");
        log->capacity = log->capacity ? log->capacity * 2 : 256;
        log->spans = realloc(log->spans, log->capacity * 2 * sizeof(uint64_t));
        require(log->spans != NULL, "no space for stores");
    }
    log->spans[2 * log->count] = address;
    log->spans[2 * log->count + 1] = (uint64_t)size;
    ++log->count;
}

/* A trace records the number of preceding writes, the register bank and
 * a caller-selected memory window at every PC in the requested ranges.
 * The stop PC itself is observed but its instruction never executes. */
struct trace {
    uint64_t *spec;
    struct store_log *writes;
    unsigned char *entries;
    size_t count, width;
};

static void checkpoint(uc_engine *cpu, uint64_t pc, uint32_t size, void *context) {
    (void)size;
    struct trace *trace = context;
    uint64_t *spec = trace->spec;
    require(trace->count < spec[3], "too many trace events");
    unsigned char *p = trace->entries + trace->width * trace->count++;
    uint64_t stores = trace->writes->count;
    memcpy(p, &stores, sizeof stores);
    registers(cpu, (uint64_t *)(p + 8), 0, NULL);
    if (spec[1]) check(uc_mem_read(cpu, spec[0], p + 792, spec[1]));
    if (pc == spec[2] || pc == spec[5]) check(uc_emu_stop(cpu));
}

static size_t install_trace(uc_engine *cpu, struct trace *trace, uint64_t *spec, size_t n) {
    require(n >= 48 && spec[1] <= 4096 && spec[1] % 8 == 0 &&
            spec[3] > 0 && spec[3] <= 8192 && spec[4] > 0 && spec[4] <= 128 &&
            48 + 16 * spec[4] <= n, "invalid trace table");
    trace->spec = spec;
    trace->width = 792 + spec[1];
    trace->entries = malloc(trace->width * spec[3]);
    require(trace->entries != NULL, "no space for trace");
    for (size_t i = 0; i < spec[4]; ++i) {
        uint64_t lo = spec[6+2*i], hi = spec[7+2*i];
        require(lo <= hi, "invalid trace range");
        uc_hook hook;
        check(uc_hook_add(cpu, &hook, UC_HOOK_CODE, (void *)checkpoint, trace, lo, hi));
    }
    return 48 + 16 * spec[4];
}

static void exchange(uc_engine *cpu, uint64_t *frame, size_t n, FILE *send, FILE *receive, int trials, struct store_log *log, int tracing) {
    require(n >= 56 && (tracing ? frame[0] == 5 : trials ? frame[0] == (log ? 4u : 3u) : (frame[0] <= 2 && (frame[0] == 2) == (send == NULL))) &&
            frame[1] <= 128, "invalid bridge header");
    size_t maps = frame[1], outer = 16 + 24*maps;
    int both = frame[0] == 0, watch = frame[0] == 2;
    struct trace trace = {.writes = log};
    struct watch observations = {0};
    require(outer + 40 <= n, "missing execution bounds");
    for (size_t i = 0; i < maps; ++i) {
        uint64_t *map = frame + 2 + 3*i;
        check(uc_mem_map(cpu, map[0], map[1], map[2]));
    }
    uint64_t *cmd = frame + outer/8;
    size_t writes = cmd[3], reads = cmd[4], header = trials ? 832 : (both || watch || tracing) ? 816 : 40;
    require(writes <= 128 && reads <= 128 && cmd[2] && cmd[2] <= ((watch || tracing) ? 180000000 : 50000000),
            "invalid execution bounds");
    size_t at = outer + header + 16*(writes+reads);
    require(at <= n && (trials || both || ((watch || tracing) && maps) || (!maps && !writes)), "invalid span table");
    uint64_t *spans = cmd + header/8;
    if (tracing) at += install_trace(cpu, &trace, frame + at/8, n-at);
    if (watch) at += install_watch(cpu, &observations, frame + at/8, n-at);
    size_t answer = 800;
    for (size_t i = 0; i < writes+reads; ++i) {
        size_t length = spans[2*i+1];
        require(length <= 1048576, "oversized span");
        if (i < writes) {
            require(length <= n-at, "truncated installation");
            if (maps || trials) check(uc_mem_write(cpu, spans[2*i], (unsigned char *)frame+at, length));
            at += length;
        } else {
            answer += length;
        }
    }
    require(at == n, "trailing payload");
    uint64_t bank[98] = {0};
    if (maps || trials) {
        bank[0] = cmd[0];
        memcpy(bank+1, cmd+5, 776);
        /* Repeated trials leave all unselected registers untouched. */
        registers(cpu, bank, 1, trials ? cmd+102 : NULL);
    }
    if (both) {
        send_bytes(send, cmd, n-outer);
        flush(send);
        copy_bytes(receive, stdout, answer);
        flush(stdout);
    }

    /* Entry and return exchange roles. Invalidate translated exits. */
    check(uc_ctl_flush_tb(cpu));
    if (tracing) {
        uint64_t status = uc_emu_start(cpu, cmd[0], cmd[1], cmd[2], 0);
        uint64_t count = trace.count;
        send_bytes(stdout, &status, sizeof status);
        send_bytes(stdout, &count, sizeof count);
        send_bytes(stdout, trace.entries, trace.width * trace.count);
        free(trace.entries);
    } else if (watch) {
        check(uc_emu_start(cpu, cmd[0], cmd[1], cmd[2], 0));
        uint64_t count = observations.count;
        send_bytes(stdout, &count, sizeof count);
        send_bytes(stdout, observations.samples, observations.used);
        free(observations.samples);
    } else {
        check(uc_emu_start(cpu, cmd[0], cmd[1], 0, cmd[2]));
    }
    registers(cpu, bank, 0, NULL);
    send_bytes(stdout, bank, sizeof bank);
    for (size_t i = writes; i < writes+reads; ++i) {
        static unsigned char bytes[1048576];
        check(uc_mem_read(cpu, spans[2*i], bytes, spans[2*i+1]));
        send_bytes(stdout, bytes, spans[2*i+1]);
    }
    if (log) {
        uint64_t count = log->count;
        send_bytes(stdout, &count, sizeof count);
        if (count) send_bytes(stdout, log->spans, count * 2 * sizeof(uint64_t));
        log->count = 0;
    }
    flush(stdout);
}

int main(int argc, char **argv) {
    uint32_t version = uc_version(NULL, NULL);
    if (argc == 2 && !strcmp(argv[1], "--version")) {
        printf("%u.%u.%u\n", version >> 24, version >> 16 & 255, version >> 8 & 255);
        return 0;
    }
    uint64_t zero = 0, one = 1;
    int tracing = argc == 2 && !strcmp(argv[1], "--trace");
    int single = tracing || (argc == 2 && !strcmp(argv[1], "--unicorn"));
    int stores = argc == 2 && !strcmp(argv[1], "--stores");
    int trials = stores || (argc == 2 && !strcmp(argv[1], "--trials"));
    struct store_log log = {0};
    require((argc == 1 || single || trials) && *(unsigned char *)&one, "little endian host required");
    FILE *send = NULL, *receive = NULL, *report = fdopen(5, "wb");
    require(report != NULL, "missing report stream");
    if (!single && !trials) {
        send = fdopen(3, "wb");
        receive = fdopen(4, "rb");
        require(send && receive, "missing Sail stream");
    }
    uc_engine *cpu = NULL;
    for (;;) {
        size_t n;
        require(scanf("%zu", &n) == 1 && getchar() == '\n' && n <= 67108864, "invalid bridge frame");
        if (!n) break;
        uint64_t *frame = malloc(n);
        require(frame && fread(frame, 1, n, stdin) == n && getchar() == '\n', "short bridge frame");
        /* A fresh mapping table starts a new scalar test sequence.
         * Zero maps preserve the entire previous Unicorn state. */
        if (stores && cpu && n >= 16 && frame[1]) {
            check(uc_close(cpu));
            cpu = NULL;
        }
        if (!cpu) {
            check(uc_open(UC_ARCH_ARM64, UC_MODE_ARM, &cpu));
            if (!trials && !tracing) check(uc_ctl_set_cpu_model(cpu, UC_CPU_ARM64_MAX));
            if (stores || tracing) {
                uc_hook hook;
                check(uc_hook_add(cpu, &hook, UC_HOOK_MEM_WRITE, (void *)record_store, &log, 1, 0));
            }
        }
        exchange(cpu, frame, n, send, receive, trials, stores || tracing ? &log : NULL, tracing);
        if (single) {
            check(uc_close(cpu));
            cpu = NULL;
        }
        free(frame);
    }
    if (cpu) check(uc_close(cpu));
    free(log.spans);
    if (!single && !trials) {
        send_bytes(send, &zero, sizeof zero);
        flush(send);
        require(getc(receive) == EOF && feof(receive), "extra Sail output");
    }
    int c;
    while ((c = getchar()) != EOF) require(putc(c, report) != EOF, "report write failed");
    require(feof(stdin), "report read failed");
    flush(report);
    return 0;
}
