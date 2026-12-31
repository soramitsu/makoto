// Small generated-model excerpt for declaration and trace generation.
enum zFlag { zOpen, zClosed, zFuzzzz };
struct zz5vecz8z5bvz9 { size_t len; lbits *data; };
struct zz5vecz8z5bv64z9 { size_t len; uint64_t *data; };
struct zFPSR_Type {uint64_t zbits;};
struct zTMState {
  uint64_t zdepth;
  bool zactive;
  int64_t zRt;
  uint64_t znPC;
};
struct zProcState {enum zFlag zflag; struct zTMState ztm; uint64_t zlo;};
struct ztuple_z8z5bvzCz0z5bv4z9 {lbits zfirst; uint64_t zsecond;};
enum zFlag zAlarm;
struct zProcState zPSTATE;
struct zFPSR_Type zFPSR;
uint64_t zCPTR_EL3;
uint64_t zZCR_EL3;
uint64_t zSMCR_EL3;
uint64_t zTCR_EL3;
uint64_t zCPACR_EL1;
uint64_t zFPEXC32_EL2;
uint64_t z__currentCond;
uint64_t z__ThisInstr;
uint64_t z__ThisInstrEnc;
bool z__BranchTaken;
uint64_t z_PC;
uint64_t zSP_EL0;
zz5vecz8z5bvz9 z_Z;
zz5vecz8z5bvz9 z_P;
zz5vecz8z5bvz9 z_ZA;
lbits z_ZT0;
uint64_t zR0;
uint64_t zR1;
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
enum kind_zexception { Kind_zAbort };
struct zexception { enum kind_zexception kind; };
static void CREATE(zexception)(struct zexception *zex);

void zPair(struct ztuple_z8z5bvzCz0z5bv4z9 *zanswer, lbits zx, uint64_t zy)
{
  zanswer->zsecond = zy;
}
uint64_t zCode(uint64_t zx)
{
  return zx;
}
unit zexecute_Test(int64_t zn, lbits zx, sbits zy, uint64_t zc)
{
  struct ztuple_z8z5bvzCz0z5bv4z9 pair;
  zPair(&pair, zx, zCode(zc));
  return UNIT;
}
unit zexecute_Skip(unit zx)
{
  return UNIT;
}
