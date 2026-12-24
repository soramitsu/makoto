/* Give the unchanged recording routines synthetic register banks and
 * byte callbacks, with the same GMP limb and FILE operations as a run.
 * The fixture neither executes nor simulates the instruction handler. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>

_Static_assert(GMP_NUMB_BITS == 64, "64-bit limbs required");
static const uint64_t table = 0x40000000;
enum { SP = 31, NZCV, V, WORDS = V + 64 };

static uint64_t z_PC, zSP_EL0, *gprs[31], trace_pc, calls;
static struct { uint64_t zN, zZ, zC, zV; } zPSTATE;
static struct limb_pair { uint64_t len; mpz_t *bits; } regs[32];
static struct { size_t len; struct limb_pair *data; } z_Z = {32, regs};
static mpz_t vectors[32];

static void require_ok(bool value, const char *msg) {
    if (!value) { fprintf(stderr, "%s\n", msg); exit(41); }
}

static void trace_access(uint64_t address, bool writing) {
    (void)address;
    (void)writing;
    ++calls;
}

#include "regenerated_run.h"

bool z__BranchTaken, zSPESamplePreviousBranchAddressValid, z__last_branch_valid;
enum zBranchType zBranchtypetaken;
static const enum zBranchType kinds[] = {
    zBranchType_DIRCALL, zBranchType_DIR, zBranchType_RET,
    zBranchType_RESET, zBranchType_UNKNOWN,
    zBranchType_INDCALL, zBranchType_ERET, zBranchType_DBGEXIT,
    zBranchType_INDIR, zBranchType_EXCEPTION, zBranchType_TMFAIL
};

static uint64_t next(void) {
    uint64_t x;
    require_ok(fread(&x, sizeof(x), 1, stdin) == 1, "missing fixture word");
    return x;
}

static void sample(void) {
    static uint64_t values[31];
    z_PC = next();
    uint64_t tag = next(), mask = next();
    require_ok(tag < sizeof(kinds)/sizeof(kinds[0]) && mask < 8, "invalid fixture");
    zBranchtypetaken = kinds[tag];
    z__BranchTaken = mask & 1;
    zSPESamplePreviousBranchAddressValid = (mask >> 1) & 1;
    z__last_branch_valid = (mask >> 2) & 1;
    for (unsigned i = 0; i < 31; ++i) {
        values[i] = next();
        gprs[i] = &values[i];
    }
    zSP_EL0 = next();
    uint64_t nzcv = next();
    zPSTATE.zN = (nzcv >> 31) & 1;
    zPSTATE.zZ = (nzcv >> 30) & 1;
    zPSTATE.zC = (nzcv >> 29) & 1;
    zPSTATE.zV = (nzcv >> 28) & 1;
    for (unsigned i = 0; i < 32; ++i) {
        uint64_t halves[2];
        halves[0] = next();
        halves[1] = next();
        mpz_import(vectors[i], 2, -1, 8, -1, 0, halves);
    }
}

int main(void) {
    for (unsigned i = 0; i < 32; ++i) {
        mpz_init(vectors[i]);
        regs[i].len = 128;
        regs[i].bits = &vectors[i];
    }
    sample();
    begin_cuts();
    uint64_t steps = next();
    while (steps--) {
        uint64_t n = next();
        step_start();
        observe_byte(0, 300, false);  /* gated by zero trace_pc */
        trace_pc = z_PC;
        for (uint64_t i = 0; i < n; ++i) {
            uint64_t addr = next();
            uint64_t value = next();
            bool write = next() != 0;
            observe_byte(addr, value, write);
        }
        trace_pc = 0;
        require_ok(calls == n, "callback count");
        calls = 0;
        sample();
        step_save();
        observe_cut();
    }
    end_cuts();
    require_ok(getchar() == EOF, "unused fixture");
    for (unsigned i = 0; i < 32; ++i) mpz_clear(vectors[i]);
    return 0;
}
