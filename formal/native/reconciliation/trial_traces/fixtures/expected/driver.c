#include "sail.h"
#include "rts.h"
#include <stdio.h>
#include <stdlib.h>
extern uint64_t z_PC;
extern bool have_exception;
struct zz5vecz8z5bvz9 {
  size_t len;
  lbits *data;
};
typedef struct zz5vecz8z5bvz9 zz5vecz8z5bvz9;
struct zFPCR_Type {uint64_t zbits;};
struct zFPSR_Type {uint64_t zbits;};
struct zCPTR_EL3_Type {uint64_t zbits;};
extern uint64_t zR2;
extern uint64_t zR3;
extern uint64_t zR4;
extern uint64_t zR5;
extern uint64_t zR6;
extern uint64_t zR7;
extern uint64_t zR8;
extern uint64_t zR9;
extern uint64_t zR10;
extern uint64_t zR11;
extern uint64_t zR12;
extern uint64_t zR13;
extern uint64_t zR14;
extern uint64_t zR15;
extern uint64_t zR16;
extern uint64_t zR17;
extern uint64_t zR18;
extern uint64_t zR19;
extern uint64_t zR20;
extern uint64_t zR21;
extern uint64_t zR22;
extern uint64_t zR23;
extern uint64_t zR24;
extern uint64_t zR25;
extern uint64_t zR26;
extern uint64_t zR27;
extern uint64_t zR28;
extern uint64_t zR29;
extern uint64_t zR30;
extern zz5vecz8z5bvz9 z_Z;
extern bool zHaveAltFP(unit);
extern bool zHaveFJCVTZSExt(unit);
extern struct zFPCR_Type zFPCR;
extern struct zFPSR_Type zFPSR;
extern struct zCPTR_EL3_Type zCPTR_EL3;

static void observe(void) {
    if (have_exception || !mpz_fits_ulong_p(zSEE) || z_Z.len != 32) exit(21);
    struct zProcState p = zPSTATE;
    uint64_t state[] = {
        z_PC, z__ThisInstr, mpz_get_ui(zSEE), p.zN*8 + p.zZ*4 + p.zC*2 + p.zV,
        p.zEL, p.zSP, p.znRW, zESR_EL3.zbits, zFAR_EL3, zELR_EL3,
        zSPSR_EL3.zbits, zFPCR.zbits, zFPSR.zbits, zCPTR_EL3.zbits,
        zHaveAltFP(UNIT), zHaveFJCVTZSExt(UNIT),
        zR0, zR1, zR2, zR3, zR4, zR5, zR6, zR7, zR8, zR9, zR10, zR11, zR12, zR13, zR14, zR15, zR16, zR17, zR18, zR19, zR20, zR21, zR22, zR23, zR24, zR25, zR26, zR27, zR28, zR29, zR30
    };
    uint64_t simd[64];
    for (unsigned j=0;j<32;j++) {
        lbits v=z_Z.data[j];
        if (v.len<128 || mpz_sgn(*v.bits)<0 || mpz_sizeinbase(*v.bits,2)>128) exit(22);
        simd[2*j] = mpz_getlimbn(*v.bits,0);
        simd[2*j+1] = mpz_getlimbn(*v.bits,1);
    }
    if (fwrite(state,sizeof state,1,stdout)!=1 || fwrite(simd,sizeof simd,1,stdout)!=1) exit(23);
}
int main(void) {
    _Static_assert(GMP_NUMB_BITS==64, "expected 64-bit GMP limbs");
    uint32_t n,code[512];
    if (fread(&n,4,1,stdin)!=1 || n==0 || n>512 ||
        fread(code,4,n,stdin)!=n || fgetc(stdin)!=EOF || ferror(stdin)) return 24;
    model_init();
    z__InitSystem(UNIT);
    for (unsigned i=0;i<n;i++)
        for (unsigned j=0;j<4;j++) write_mem(4*i+j,(code[i]>>(8*j))&255);
    observe();
    for (unsigned i=0;i<n;i++) { zstep_model(UNIT); observe(); }
    model_fini();
    return fflush(stdout)!=0;
}
