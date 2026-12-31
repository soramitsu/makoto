/* Host adapter for the Unicorn C API. The Makoto program supplies the
 * memory map, the first state, the boundaries and one table of objects per
 * segment. This adapter runs the code once and records the state at every
 * boundary and the bytes that each segment reads and writes. It makes no
 * claim about either. An access outside the table ends the run with status
 * 3. No later state is written, whatever Unicorn still executes.
 *
 * Input words: start, stop, instruction limit, then the numbers of maps,
 * installed blocks, boundaries, windows and segments. The register bank
 * and the tables follow in that order, then the installed bytes.
 * Standard output has each state, FD 3 the accesses per segment and FD 4
 * the installed blocks after the run. */
#include <stdint.h>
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

static uint64_t *words(size_t count) {
    require(count <= 4096, "oversized table");
    uint64_t *data = malloc(count * 8 + 1);
    require(data && fread(data, 8, count, stdin) == count, "short table");
    return data;
}

static void send(FILE *out, const void *data, size_t size) {
    require(fwrite(data, 1, size, out) == size, "short write");
}

/* PC, 31 general registers, SP, flags and 32 double-width registers. */
static void registers(uc_engine *cpu, uint64_t bank[98], int write) {
    int names[66] = {UC_ARM64_REG_PC};
    void *values[66];
    for (int i = 0; i < 29; ++i) names[1+i] = UC_ARM64_REG_X0+i;
    names[30] = UC_ARM64_REG_X29;
    names[31] = UC_ARM64_REG_X30;
    names[32] = UC_ARM64_REG_SP;
    names[33] = UC_ARM64_REG_NZCV;
    for (int i = 0; i < 32; ++i) names[34+i] = UC_ARM64_REG_Q0+i;
    for (int i = 0; i < 66; ++i) values[i] = bank + (i < 34 ? i : 34+2*(i-34));
    if (write) check(uc_reg_write_batch(cpu, names, values, 66));
    else check(uc_reg_read_batch(cpu, names, values, 66));
}

struct segment {
    uint64_t count, *spans; /* address, length, access bits */
    uint64_t (*bytes)[2];
    unsigned char **masks;
};

struct run {
    struct segment *segments;
    uint64_t total, current, windows, *window;
    int over, fault;
};

static void state(uc_engine *cpu, struct run *run) {
    uint64_t bank[98] = {0};
    unsigned char data[4096];
    registers(cpu, bank, 0);
    send(stdout, bank, sizeof bank);
    for (uint64_t i = 0; i < run->windows; ++i) {
        uint64_t *w = run->window + 2*i;
        require(w[1] <= sizeof data, "oversized window");
        check(uc_mem_read(cpu, w[0], data, w[1]));
        send(stdout, data, w[1]);
    }
}

static void boundary(uc_engine *cpu, uint64_t address, uint32_t size, void *context) {
    struct run *run = context;
    (void)address;
    (void)size;
    if (run->fault) return;
    state(cpu, run);
    if (run->current+1 < run->total) ++run->current;
    else {
        run->over = 1;
        check(uc_emu_stop(cpu));
    }
}

static void transfer(uc_engine *cpu, uc_mem_type kind, uint64_t address,
                   int size, int64_t value, void *context) {
    struct run *run = context;
    struct segment *s = run->segments + run->current;
    int write = kind == UC_MEM_WRITE;
    (void)value;
    if (run->fault) return;
    for (uint64_t i = 0; i < s->count; ++i) {
        uint64_t *span = s->spans + 3*i, at = address - span[0];
        if (address < span[0] || at >= span[1] || (uint64_t)size > span[1]-at) continue;
        if (size <= 0 || !(span[2] >> write & 1)) break;
        s->bytes[i][write] += size;
        for (int j = 0; j < size; ++j) s->masks[i][at+j] |= 1+write;
        return;
    }
    fprintf(stderr, "out-of-frame Unicorn access in segment %llu: %s of %d bytes at %#llx\n",
            (unsigned long long)run->current, write ? "write" : "read", size,
            (unsigned long long)address);
    run->fault = 1;
    check(uc_emu_stop(cpu));
}

int main(void) {
    uint64_t one = 1;
    require(*(unsigned char *)&one, "little endian host required");
    FILE *accesses = fdopen(3, "wb"), *after = fdopen(4, "wb");
    require(accesses && after, "missing output stream");
    uint64_t *head = words(8);
    for (int i = 3; i < 8; ++i) require(head[i] <= 1024, "oversized table");
    uint64_t *bank = words(98), *maps = words(3*head[3]), *blocks = words(2*head[4]);
    uint64_t *stops = words(head[5]);
    struct run run = {.total = head[7], .windows = head[6]};
    run.window = words(2*head[6]);
    require(run.total > 0, "missing segments");
    run.segments = calloc(run.total, sizeof *run.segments);
    require(run.segments != NULL, "no space for segments");
    for (uint64_t i = 0; i < run.total; ++i) {
        struct segment *s = run.segments + i;
        uint64_t *n = words(1);
        s->count = *n;
        free(n);
        require(s->count <= 64, "oversized segment");
        s->spans = words(3*s->count);
        s->bytes = calloc(s->count+1, sizeof *s->bytes);
        s->masks = calloc(s->count+1, sizeof *s->masks);
        require(s->bytes && s->masks, "no space for segment");
        for (uint64_t j = 0; j < s->count; ++j) {
            require(s->spans[3*j+1] <= 1 << 24, "oversized object");
            s->masks[j] = calloc(s->spans[3*j+1]+1, 1);
            require(s->masks[j] != NULL, "no space for object");
        }
    }
    uc_engine *cpu;
    check(uc_open(UC_ARCH_ARM64, UC_MODE_ARM, &cpu));
    check(uc_ctl_set_cpu_model(cpu, UC_CPU_ARM64_MAX));
    for (uint64_t i = 0; i < head[3]; ++i)
        check(uc_mem_map(cpu, maps[3*i], maps[3*i+1], maps[3*i+2]));
    unsigned char *data = NULL;
    for (uint64_t i = 0; i < head[4]; ++i) {
        size_t size = blocks[2*i+1];
        require(size <= 1 << 24, "oversized block");
        data = realloc(data, size+1);
        require(data && fread(data, 1, size, stdin) == size, "short block");
        check(uc_mem_write(cpu, blocks[2*i], data, size));
    }
    require(getchar() == EOF, "trailing input");
    registers(cpu, bank, 1);
    state(cpu, &run);
    uc_hook hook;
    check(uc_hook_add(cpu, &hook, UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, (void *)transfer, &run, 1, 0));
    for (uint64_t i = 0; i < head[5]; ++i)
        check(uc_hook_add(cpu, &hook, UC_HOOK_CODE, (void *)boundary, &run, stops[i], stops[i]));
    uc_err ended = uc_emu_start(cpu, head[0], head[1], 0, head[2]);
    if (run.fault) return 3;
    check(ended);
    if (!run.over) state(cpu, &run);
    for (uint64_t i = 0; i <= run.current; ++i) {
        struct segment *s = run.segments + i;
        uint64_t start[2] = {i, s->count};
        send(accesses, start, sizeof start);
        for (uint64_t j = 0; j < s->count; ++j) {
            uint64_t row[3] = {s->bytes[j][0], s->bytes[j][1], s->spans[3*j+1]};
            send(accesses, row, sizeof row);
        }
        for (uint64_t j = 0; j < s->count; ++j) send(accesses, s->masks[j], s->spans[3*j+1]);
    }
    for (uint64_t i = 0; i < head[4]; ++i) {
        size_t size = blocks[2*i+1];
        data = realloc(data, size+1);
        require(data != NULL, "no space for block");
        check(uc_mem_read(cpu, blocks[2*i], data, size));
        send(after, data, size);
    }
    check(uc_close(cpu));
    require(fflush(stdout) == 0 && fclose(accesses) == 0 && fclose(after) == 0, "write failed");
    return 0;
}
