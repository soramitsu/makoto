
#define main adapter_main
#include "vector_sail.c"
#undef main
struct zEDSCR_Type {uint64_t zbits;};
extern struct zEDSCR_Type z_EDSCR;
extern uint64_t zTPIDR_EL0;
extern bool zHalted(unit);
int main(void) {
    boot();
    uint64_t mode, pc;
    receive(&mode, sizeof(mode));
    require_ok(mode <= 2 && !zHalted(UNIT), "unexpected boot state");
    if (mode == 1) zTPIDR_EL0 ^= UINT64_MAX;
    /* v8_base.sail DebugHalt_EDBGRQ. TopLevel tests Halted before fetch. */
    if (mode == 2) z_EDSCR.zbits = (z_EDSCR.zbits & ~UINT64_C(63)) | 0x13;
    require_ok(zHalted(UNIT) == (mode == 2), "unexpected debug state");
    receive(&pc, sizeof(pc));
    run(pc);
    receive(&pc, sizeof(pc));
    require_ok(pc == 0, "expected one trial");
    model_fini();
    return 0;
}
