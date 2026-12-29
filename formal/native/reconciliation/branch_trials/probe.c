
#define main adapter_main
#include "vector_sail.c"
#undef main
#include "kind.h"
extern bool z__BranchTaken, zHaveBRBExt(unit), zHaveStatisticalProfiling(unit);
extern enum zBranchType zBranchtypetaken;
extern bool zSPESamplePreviousBranchAddressValid, zSPESampleInFlight, z__last_branch_valid;
extern bool zStatisticalProfilingEnabled(unit), zBranchRecordAllowed(uint64_t);
extern uint64_t zBTypeNext;
extern struct zCTIDEVCTL_Type {uint64_t zbits;} zCTIDEVCTL;
extern struct zEDECR_Type {uint64_t zbits;} zEDECR;
extern uint64_t z_get_CTIDEVCTL_Type_RCE(struct zCTIDEVCTL_Type);
extern uint64_t z_get_EDECR_Type_RCE(struct zEDECR_Type);
extern bool zHaveDoPD(unit), zHaveGCS(unit), zGCSPCREnabled(uint64_t);

int main(void) {
    boot();
    require_ok(zHaveBRBExt(UNIT) && zHaveStatisticalProfiling(UNIT), "feature bits");
    require_ok(!zStatisticalProfilingEnabled(UNIT) && !zSPESampleInFlight, "sampling");
    require_ok(!zBranchRecordAllowed(zPSTATE.zEL), "branch recording");
    require_ok(!(zHaveGCS(UNIT) && zGCSPCREnabled(zPSTATE.zEL)), "guarded control stack");
    require_ok(!(zHaveDoPD(UNIT) ? z_get_CTIDEVCTL_Type_RCE(zCTIDEVCTL)
                                 : z_get_EDECR_Type_RCE(zEDECR)), "reset catch enabled");
    require_ok(!zSPESamplePreviousBranchAddressValid && z__BranchTaken, "boot state");
    bool last = z__last_branch_valid;
    uint64_t pc, word, flags, reg, value, link, next, written;
    int kind, taken;
    unsigned long long count=0, jumps=0, different=0;
    enum zBranchType initial = zBranchtypetaken;
    require_ok(initial == (ALIGNED ? zBranchType_RESET : zBranchType_DIRCALL), "boot branch type");
    unsigned long long start[33], words[29][3];
    unsigned char stack[4096], header[192], pointer[8], dest[96];
    receive(start, sizeof start);
    receive(stack, sizeof stack);
    receive(header, sizeof header);
    receive(pointer, sizeof pointer);
    receive(dest, sizeof dest);
    receive(words, sizeof words);
    z_PC = start[0];
    for (int i=0; i<31; i++) *gprs[i] = start[i+1];
    zSP_EL0 = start[32];
    for (int i=0; i<32; i++) mpz_set_ui(*z_Z.data[i].bits,0);
    for (int i=0; i<4096; i++) write_mem(0x30ffff000ULL+i, stack[i]);
    for (int i=0; i<192; i++) write_mem(0x320002000ULL+i, header[i]);
    for (int i=0; i<8; i++) write_mem(0x320000000ULL+i, pointer[i]);
    for (int i=0; i<96; i++) write_mem(0x330000fa0ULL+i, dest[i]);
    for (int j=0; j<29; j++)
        for (int k=0; k<4; k++) write_mem(words[j][0]+k,(words[j][1]>>(8*k))&255);
    unsigned prefix_mask = 0;
    for (int j=0; j<29; j++) {
        require_ok(z_PC == words[j][0], "entry PC");
        zstep_model(UNIT);
        require_ok(!have_exception && !zPSTATE.zEL && z_PC == words[j][2], "entry successor");
        bool branch = j==6 || j==26 || j==28;
        require_ok(z__BranchTaken == branch, "entry branch");
        if (branch) last = false;
        require_ok(!zSPESamplePreviousBranchAddressValid && z__last_branch_valid == last,
                   "entry record state");
        enum zBranchType expected = j==28 ? zBranchType_DIR :
                                     j>=6 ? zBranchType_DIRCALL : zBranchType_UNKNOWN;
        if (expected != zBranchtypetaken) prefix_mask |= 1U<<j;
        require_ok(ALIGNED || zBranchtypetaken == zBranchType_DIRCALL, "old entry kind");
    }
    require_ok(prefix_mask == (ALIGNED ? 0U : 0x1000003fU), "entry branch register");
    int prefix_kind = zBranchtypetaken;
    bool reset = false;
    while (1) {
        unsigned long long row[10];
        size_t n = fread(row, sizeof(row[0]), 10, stdin);
        if (!n && feof(stdin)) break;
        require_ok(n == 10, "short case");
        pc=row[0]; word=row[1]; flags=row[2]; reg=row[3]; value=row[4];
        link=row[5]; next=row[6]; written=row[7]; kind=row[8]; taken=row[9];
        require_ok(reg < 30 && flags < 16 && 0 <= kind && kind <= 2, "operand");
        z_PC = pc;
        *gprs[reg] = value;
        *gprs[30] = link;
        zPSTATE.zN=(flags>>3)&1; zPSTATE.zZ=(flags>>2)&1;
        zPSTATE.zC=(flags>>1)&1; zPSTATE.zV=flags&1;
        zBranchtypetaken = zBranchType_UNKNOWN;
        z__BranchTaken = true;
        zSPESamplePreviousBranchAddressValid = true;
        z__last_branch_valid = true;
        for (int i=0;i<4;i++) write_mem(pc+i,(word>>(8*i))&255);
        zstep_model(UNIT);
        require_ok(!have_exception && !zPSTATE.zEL && !zPSTATE.znRW, "exception");
        require_ok(z_PC == next && *gprs[30] == written, "PC or link");
        require_ok(z__BranchTaken == taken, "taken flag");
        require_ok(kind != 2 || !zBTypeNext, "return type");
        require_ok(zSPESamplePreviousBranchAddressValid == !taken, "SPE previous target");
        require_ok(z__last_branch_valid == !taken, "last branch");
        enum zBranchType tag = kind==2 ? zBranchType_RET :
                             (kind==1 ? zBranchType_DIRCALL : zBranchType_DIR);
        enum zBranchType wanted = taken ? tag : zBranchType_UNKNOWN;
        different += zBranchtypetaken != wanted;
        require_ok(zBranchtypetaken == (ALIGNED ? wanted : zBranchType_UNKNOWN), "hint");
        if (!taken && !reset) {
            zBranchtypetaken = zBranchType_RESET;
            z_PC = pc;
            zstep_model(UNIT);
            require_ok(z_PC == next && !have_exception && !z__BranchTaken, "reset continuation");
            require_ok(zBranchtypetaken == (ALIGNED ? zBranchType_UNKNOWN : zBranchType_RESET),
                       "reset register");
            reset = true;
        }
        count++;
        jumps += taken;
    }
    require_ok(reset, "missing reset case");
    printf("{\"prefix_kind\":%d,\"prefix_mask\":%d,\"reset\":true,\"initial\":%d,\"cases\":%llu,\"taken\":%llu,\"different\":%llu}\n",
           prefix_kind,prefix_mask,(int)initial,count,jumps,different);
    model_fini();
    return 0;
}
