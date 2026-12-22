/* Passive observer for both of the existing retail adapters. The generated
 * emulator is a separate, unchanged translation unit. Only the adapter and
 * the Sail runtime's two byte primitives refer to this observer. */
#include <string.h>
#include "kind.h"
#include "step_stream.h"

extern bool z__BranchTaken, zSPESamplePreviousBranchAddressValid, z__last_branch_valid;
extern enum zBranchType zBranchtypetaken;
static FILE *branch_stream;

/* The underlying trace counts accesses and checks write permissions. The
 * step stream also retains their order and every address and byte value. */
void observe_byte(uint64_t address, uint64_t value, bool writing) {
    if (!trace_pc) return;
    trace_access(address, writing);
    step_byte(address, value, writing);
}

static void observe_cut(void) {
    int kind;
    switch (zBranchtypetaken) {
    case zBranchType_DIRCALL: kind = 0; break;
    case zBranchType_DIR: kind = 1; break;
    case zBranchType_RET: kind = 2; break;
    case zBranchType_RESET: kind = 3; break;
    case zBranchType_UNKNOWN: kind = 4; break;
    default: require_ok(false, "unexpected branch kind"); return;
    }
    int event = kind | (z__BranchTaken << 3) | (zSPESamplePreviousBranchAddressValid << 4)
                     | (z__last_branch_valid << 5);
    require_ok(fputc(event, branch_stream) != EOF, "write branch sample");
}

static void begin_cuts(void) {
    step_open();
    FILE *bank = fopen("bank.bin", "wbx");
    require_ok(bank && fwrite(&z_PC, 8, 1, bank) == 1 &&
               fwrite(stream.before, sizeof(stream.before), 1, bank) == 1 &&
               !fclose(bank), "record initial bank");
    branch_stream = fopen("branches.bin", "wbx");
    require_ok(branch_stream != NULL, "create branch stream");
    observe_cut();
}

static void end_cuts(void) {
    step_close();
    require_ok(!fclose(branch_stream), "close branch stream");
}
