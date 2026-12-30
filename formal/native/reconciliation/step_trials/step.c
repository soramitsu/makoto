/* Host adapter for the Unicorn C API. Standard input holds 16 data pages
 * and one record for each trial: the address, the instruction word, the
 * page or -1, and the registers. The answer to each record has the status,
 * the registers, all data accesses and the page. The adapter makes no
 * assertion about them. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unicorn/unicorn.h>

enum { PAGE = 4096, TRIALS = 16, BANK = 66, EVENTS = 64 };
static const uint64_t DATA = 0x230000000, CODE = 0x100000000, SIZE = 0x50000;

struct event { uint64_t address; uint32_t size, write; };
static struct event events[EVENTS];
static uint64_t count;

static void require(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "%s\n", message);
        exit(1);
    }
}

static void check(uc_err error) {
    if (error != UC_ERR_OK) require(0, uc_strerror(error));
}

static void record(uc_engine *cpu, uc_mem_type kind, uint64_t address, int size, int64_t value, void *context) {
    (void)cpu; (void)value; (void)context;
    require(count < EVENTS, "too many data accesses");
    events[count++] = (struct event){address, (uint32_t)size, kind == UC_MEM_WRITE};
}

static void put(const void *data, size_t size) {
    require(fwrite(data, 1, size, stdout) == size, "short write");
}

/* x0 to x30, SP, NZCV, PC and then Q0 to Q31 as two words each. */
static void bank(int names[BANK], void *values[BANK], uint64_t words[98]) {
    for (int i = 0; i < 29; ++i) names[i] = UC_ARM64_REG_X0+i;
    names[29] = UC_ARM64_REG_X29;
    names[30] = UC_ARM64_REG_X30;
    names[31] = UC_ARM64_REG_SP;
    names[32] = UC_ARM64_REG_NZCV;
    names[33] = UC_ARM64_REG_PC;
    for (int i = 0; i < 32; ++i) names[34+i] = UC_ARM64_REG_Q0+i;
    for (int i = 0; i < BANK; ++i) values[i] = words + (i < 34 ? i : 34+2*(i-34));
}

int main(int argc, char **argv) {
    uint32_t version = uc_version(NULL, NULL);
    if (argc == 2 && !strcmp(argv[1], "--version")) {
        printf("%u.%u.%u\n", version >> 24, version >> 16 & 255, version >> 8 & 255);
        return 0;
    }
    uint64_t one = 1;
    require(argc == 1 && *(unsigned char *)&one, "little endian host required");
    static unsigned char pages[TRIALS][PAGE], page[PAGE];
    require(fread(pages, PAGE, TRIALS, stdin) == TRIALS, "missing data pages");
    uc_engine *cpu;
    uc_hook hook;
    check(uc_open(UC_ARCH_ARM64, UC_MODE_ARM, &cpu));
    check(uc_mem_map(cpu, DATA, PAGE, UC_PROT_READ | UC_PROT_WRITE));
    check(uc_mem_map(cpu, CODE, SIZE, UC_PROT_READ | UC_PROT_EXEC));
    check(uc_hook_add(cpu, &hook, UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, (void *)record, NULL, 1, 0));
    uint64_t head[3], words[98];
    int names[BANK];
    void *values[BANK];
    size_t n;
    bank(names, values, words);
    while ((n = fread(head, 1, sizeof head, stdin)) != 0) {
        require(n == sizeof head && fread(words, sizeof words, 1, stdin) == 1, "short trial");
        uint32_t word = (uint32_t)head[1];
        require(head[0] >= CODE && head[0]-CODE <= SIZE-4 && head[1] == word &&
                (head[2] < TRIALS || head[2] == UINT64_MAX), "invalid trial");
        check(uc_mem_write(cpu, head[0], &word, sizeof word));
        check(uc_ctl_flush_tb(cpu));
        check(uc_reg_write_batch(cpu, names, values, BANK));
        if (head[2] < TRIALS) check(uc_mem_write(cpu, DATA, pages[head[2]], PAGE));
        count = 0;
        uint64_t status = uc_emu_start(cpu, head[0], CODE + 0x49000, 0, 1);
        check(uc_reg_read_batch(cpu, names, values, BANK));
        put(&status, sizeof status);
        put(words, sizeof words);
        put(&count, sizeof count);
        put(events, count * sizeof *events);
        if (head[2] < TRIALS) {
            check(uc_mem_read(cpu, DATA, page, PAGE));
            put(page, PAGE);
        }
    }
    require(feof(stdin) && fflush(stdout) == 0, "incomplete output");
    check(uc_close(cpu));
    return 0;
}
