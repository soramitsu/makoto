/* Host adapter for the Unicorn C API. The Makoto program supplies the two
 * maps, the stop address and one record for each step: the registers, the
 * instruction word and an optional data page. The answer has the registers
 * after one instruction, every data access in order and the page. The
 * adapter makes no assertion about them. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unicorn/unicorn.h>

enum { PAGE = 4096, BANK = 66, WORDS = 98, EVENTS = 64 };

static uint64_t events[EVENTS][3], count;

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
    events[count][0] = address;
    events[count][1] = (uint64_t)size;
    events[count++][2] = kind == UC_MEM_WRITE;
}

static void put(const void *data, size_t size) {
    require(fwrite(data, 1, size, stdout) == size, "short write");
}

int main(int argc, char **argv) {
    uint32_t version = uc_version(NULL, NULL);
    if (argc == 2 && !strcmp(argv[1], "--version")) {
        printf("%u.%u.%u\n", version >> 24, version >> 16 & 255, version >> 8 & 255);
        return 0;
    }
    uint64_t one = 1, maps[5], head[2], bank[WORDS];
    require(argc == 1 && *(unsigned char *)&one, "little endian host required");
    require(fread(maps, sizeof maps, 1, stdin) == 1, "missing maps");
    uc_engine *cpu;
    uc_hook hook;
    check(uc_open(UC_ARCH_ARM64, UC_MODE_ARM, &cpu));
    check(uc_mem_map(cpu, maps[0], maps[1], UC_PROT_READ | UC_PROT_WRITE));
    check(uc_mem_map(cpu, maps[2], maps[3], UC_PROT_READ | UC_PROT_EXEC));
    check(uc_hook_add(cpu, &hook, UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, (void *)record, NULL, 1, 0));
    /* PC, X0 to X30, SP, the flags, then Q0 to Q31 as two words each. X29
     * and X30 are not adjacent to X28 in Unicorn's enumeration. */
    int names[BANK] = {UC_ARM64_REG_PC};
    void *values[BANK];
    for (int i = 0; i < 29; ++i) names[1+i] = UC_ARM64_REG_X0+i;
    names[30] = UC_ARM64_REG_X29;
    names[31] = UC_ARM64_REG_X30;
    names[32] = UC_ARM64_REG_SP;
    names[33] = UC_ARM64_REG_NZCV;
    for (int i = 0; i < 32; ++i) names[34+i] = UC_ARM64_REG_Q0+i;
    for (int i = 0; i < BANK; ++i) values[i] = bank + (i < 34 ? i : 34+2*(i-34));
    static unsigned char page[PAGE];
    size_t n;
    while ((n = fread(head, 1, sizeof head, stdin)) != 0) {
        require(n == sizeof head && fread(bank, sizeof bank, 1, stdin) == 1, "short step");
        uint32_t word = (uint32_t)head[0];
        require(head[0] == word && head[1] <= 1, "invalid step");
        if (head[1]) {
            require(fread(page, PAGE, 1, stdin) == 1, "short page");
            check(uc_mem_write(cpu, maps[0], page, PAGE));
        }
        uint64_t start = bank[0];
        check(uc_mem_write(cpu, start, &word, sizeof word));
        check(uc_ctl_flush_tb(cpu));
        check(uc_reg_write_batch(cpu, names, values, BANK));
        count = 0;
        check(uc_emu_start(cpu, start, maps[4], 0, 1));
        check(uc_reg_read_batch(cpu, names, values, BANK));
        put(bank, sizeof bank);
        put(&count, sizeof count);
        put(events, count * sizeof *events);
        if (head[1]) {
            check(uc_mem_read(cpu, maps[0], page, PAGE));
            put(page, PAGE);
        }
    }
    require(feof(stdin) && fflush(stdout) == 0, "incomplete output");
    check(uc_close(cpu));
    return 0;
}
