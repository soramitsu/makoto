/* A reset trial in the complete uninstrumented model. Every external input
   is a byte in RAM. The A64 MOVK sets NZCV in the SPSR value before ERET. */
#include "sail.h"
#include "rts.h"
#include "thumb_abi.h"
#include <stdio.h>
#include <stdlib.h>

extern bool zConditionHolds(uint64_t);
extern bool zConditionPassed(unit);

static void store(uint64_t address, uint32_t bits, unsigned n) {
  for (unsigned i = 0; i < n; i++) write_mem(address + i, (bits >> (8 * i)) & 255);
}

static unsigned nzcv(void) {
  return (zPSTATE.zN << 3) | (zPSTATE.zZ << 2) | (zPSTATE.zC << 1) | zPSTATE.zV;
}

int main(int argc, char **argv) {
  if (argc != 3) return 1;
  const unsigned flags = (unsigned)strtoul(argv[1], NULL, 10);
  const unsigned word = (unsigned)strtoul(argv[2], NULL, 10);
  if (flags > 15 || word < 0xd000 || word >= 0xde00) return 2;
  const uint32_t boot[] = {
    0xd280a021, 0xd51e1101, 0xd5033fdf, /* SCR_EL3 */
    0xd2b00001, 0xd51c1101, 0xd5033fdf, /* HCR_EL2 */
    0xd2803e01, 0xf2a00001 | (flags << 17), 0xd51e4001, /* SPSR_EL3 */
    0xd2820001, 0xd51e4021, 0xd69f03e0 /* ELR_EL3, ERET */
  };
  model_init();
  z__InitSystem(UNIT);
  for (unsigned i = 0; i < sizeof boot / sizeof *boot; i++) store(4*i, boot[i], 4);
  store(4096, word, 2);
  store(4098, 0x2011, 2);
  for (unsigned i = 0; i < sizeof boot / sizeof *boot; i++) {
    if (have_exception) return 3;
    zstep_model(UNIT);
  }
  if (have_exception || z_PC != 4096 || nzcv() != flags ||
      zPSTATE.zEL != 0 || zPSTATE.znRW != 1 || zPSTATE.zT != 1 || zPSTATE.zIT != 0) return 4;
  zstep_model(UNIT);
  if (have_exception || !mpz_fits_slong_p(zSEE)) return 5;
  /* Observe before querying the two actual predicates on the final state. */
  const unsigned encoded = (z__ThisInstr >> 8) & 15;
  printf("%u %u %u %llu %llu %llu %u %u %u %llu %ld %u %u",
         flags, word, (unsigned)z__ThisInstrEnc, (unsigned long long)z__ThisInstr,
         (unsigned long long)z__currentCond, (unsigned long long)zPSTATE.zIT, nzcv(),
         (unsigned)z__BranchTaken, (unsigned)zBranchtypetaken, (unsigned long long)z_PC,
         mpz_get_si(zSEE), encoded, (unsigned)zConditionHolds(encoded));
  printf(" %u\n", (unsigned)zConditionPassed(UNIT));
  if (have_exception) return 6;
  model_fini();
  return 0;
}
