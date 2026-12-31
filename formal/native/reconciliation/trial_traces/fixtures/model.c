#include "sail.h"
struct zz5vecz8z5bvz9 {
  size_t len;
  lbits *data;
};
typedef struct zz5vecz8z5bvz9 zz5vecz8z5bvz9;
struct zFPCR_Type {uint64_t zbits;};
struct zFPSR_Type {uint64_t zbits;};
struct zCPTR_EL3_Type {uint64_t zbits;};
uint64_t zR2;
uint64_t zR3;
uint64_t zR4;
uint64_t zR5;
uint64_t zR6;
uint64_t zR7;
uint64_t zR8;
uint64_t zR9;
uint64_t zR10;
uint64_t zR11;
uint64_t zR12;
uint64_t zR13;
uint64_t zR14;
uint64_t zR15;
uint64_t zR16;
uint64_t zR17;
uint64_t zR18;
uint64_t zR19;
uint64_t zR20;
uint64_t zR21;
uint64_t zR22;
uint64_t zR23;
uint64_t zR24;
uint64_t zR25;
uint64_t zR26;
uint64_t zR27;
uint64_t zR28;
uint64_t zR29;
uint64_t zR30;
zz5vecz8z5bvz9 z_Z;
bool zHaveAltFP(unit);
bool zHaveFJCVTZSExt(unit);
struct zFPCR_Type zFPCR;
struct zFPSR_Type zFPSR;
struct zCPTR_EL3_Type zCPTR_EL3;
void f(lbits *rop) {
  COPY(lbits)(rop, op.data[m]);
}
