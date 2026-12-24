/* Observe the unmodified disabled EL0 profile, then vary the incoming
 * flags, PBT, in-flight state and argument values in a private model. */
#define main adapter_main
#include "vector_sail.c"
#undef main
#include "kind.h"

extern bool zSPESamplePreviousBranchAddressValid, zSPESampleInFlight, z__last_branch_valid, z__BranchTaken;
extern bool zHaveBRBExt(unit), zHaveStatisticalProfiling(unit), zHaveEL(uint64_t);
extern bool zUsingAArch32(unit), zELUsingAArch32(uint64_t);
extern bool zProfilingBufferEnabled(unit), zStatisticalProfilingEnabled(unit), zBranchRecordAllowed(uint64_t);
extern uint64_t zSPESamplePreviousBranchAddress, zSPESampleClass, zSPESampleSubclass, zSPESampleEvents;
extern unit zBRBEBranch(enum zBranchType, bool, uint64_t);
extern unit zSPEBranch(lbits, enum zBranchType, bool, bool);
extern unit zSPEBranch__1(lbits, enum zBranchType, bool, bool, bool);

#define REG(NAME, FIELD) \
extern struct z##NAME##_Type { uint64_t zbits; } z##NAME; \
extern uint64_t z_get_##NAME##_Type_##FIELD(struct z##NAME##_Type)
#define FIELD(NAME, FIELD) z_get_##NAME##_Type_##FIELD(z##NAME)
REG(BRBFCR_EL1, PAUSED);
REG(MDCR_EL3, SBRBE);
REG(PMSIDR_EL1, PBT);
REG(PMBLIMITR_EL1, E);


extern enum zBranchType zBranchtypetaken;

static const uint64_t address = UINT64_C(0x3211234543211234);

static void check_inputs(void) {
    require_ok(!have_exception && !zPSTATE.zEL, "EL0");
    require_ok(zHaveEL(3) && !zELUsingAArch32(0) && !zUsingAArch32(UNIT), "AArch64");
    require_ok(zHaveBRBExt(UNIT) && zHaveStatisticalProfiling(UNIT), "features");
    require_ok(!FIELD(BRBFCR_EL1, PAUSED) && !FIELD(MDCR_EL3, SBRBE), "recording controls");
    require_ok(!FIELD(PMBLIMITR_EL1, E), "buffer control");
    require_ok(!zProfilingBufferEnabled(UNIT) && !zStatisticalProfilingEnabled(UNIT) &&
               !zBranchRecordAllowed(zPSTATE.zEL), "guard answers");
}

int main(void) {
    boot();
    check_inputs();
    uint64_t brbfcr = zBRBFCR_EL1.zbits, mdcr = zMDCR_EL3.zbits;
    uint64_t limit = zPMBLIMITR_EL1.zbits, pmsidr = zPMSIDR_EL1.zbits;
    uint64_t pc = z_PC;
    bool entry = z__BranchTaken;
    enum zBranchType tag = zBranchtypetaken;
    const enum zBranchType kinds[] = {zBranchType_DIR, zBranchType_DIRCALL, zBranchType_RET,
                                      zBranchType_INDIR, zBranchType_INDCALL, zBranchType_RESET};
    unsigned count[3] = {0}, changed[3] = {0};
    lbits raw;
    CREATE(lbits)(&raw);
    raw.len = 64;
    for (unsigned op = 0; op < 3; ++op) {
        for (unsigned k = 0; k < 6; ++k) {
            for (unsigned bits = 0; bits < 128; ++bits) {
                bool cond = bits & 1, taken = bits & 2, pbt = bits & 4, flight = bits & 8;
                bool prev = bits & 16, last = bits & 32;
                uint64_t x = bits & 64 ? UINT64_C(0xfedcba9876543210) : 0;
                if (!op && (!taken || kinds[k] == zBranchType_RESET)) continue;
                zPMSIDR_EL1.zbits = (pmsidr & ~(UINT64_C(1) << 24)) | ((uint64_t)pbt << 24);
                require_ok(FIELD(PMSIDR_EL1, PBT) == pbt, "PBT selector");
                zSPESampleInFlight = flight;
                zSPESamplePreviousBranchAddressValid = prev;
                z__last_branch_valid = last;
                zSPESamplePreviousBranchAddress = address;
                zSPESampleClass = 1;
                zSPESampleSubclass = 0x55;
                zSPESampleEvents = 0x153;
                check_inputs();
                mpz_set_ui(*raw.bits, x);
                switch (op) {
                    case 0: zBRBEBranch(kinds[k], cond, x); break;
                    case 1: zSPEBranch(raw, kinds[k], cond, taken); break;
                    case 2: zSPEBranch__1(raw, kinds[k], cond, taken, false); break;
                }
                require_ok(z__last_branch_valid == (op ? last : false), "record validity");
                require_ok(zSPESamplePreviousBranchAddressValid == (op && taken ? false : prev),
                           "sample validity");
                require_ok(zSPESamplePreviousBranchAddress == address && zSPESampleInFlight == flight &&
                           zSPESampleClass == 1 && zSPESampleSubclass == 0x55 && zSPESampleEvents == 0x153,
                           "sampling activity");
                require_ok(z_PC == pc && z__BranchTaken == entry && zBranchtypetaken == tag,
                           "branch state");
                require_ok(!have_exception && zBRBFCR_EL1.zbits == brbfcr && zMDCR_EL3.zbits == mdcr &&
                           zPMBLIMITR_EL1.zbits == limit && FIELD(PMSIDR_EL1, PBT) == pbt,
                           "guard state");
                ++count[op];
                changed[op] += z__last_branch_valid != last || zSPESamplePreviousBranchAddressValid != prev;
            }
        }
    }
    KILL(lbits)(&raw);
    printf("{\"BRBFCR_EL1\":%llu,\"MDCR_EL3\":%llu,\"PMBLIMITR_EL1\":%llu,\"PMSIDR_EL1\":%llu,"
           "\"cases\":[%u,%u,%u],\"changes\":[%u,%u,%u]}\n",
           (unsigned long long)brbfcr, (unsigned long long)mdcr,
           (unsigned long long)limit, (unsigned long long)pmsidr,
           count[0], count[1], count[2], changed[0], changed[1], changed[2]);
    model_fini();
    return 0;
}
