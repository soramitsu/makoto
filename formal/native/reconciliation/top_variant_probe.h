/* Included in a temporary instrumented translation unit after closing
   every callback macro. The runtime helper and exception calls are direct. */
#undef main
#include <string.h>

static int live_probe(void) {
  const uint64_t pcs[] = {0, UINT64_C(0x7fffffffffffffff), UINT64_C(0xfffffffffffffffc), UINT64_MAX};
  const long dividends[] = {-33, -32, -1, 0, 1, 16, 32, 33};
  const long divisors[] = {-8, -3, -1, 1, 3, 8};
  sail_int x, y, result;
  lbits address;
  struct ztuple_z8z5izCz0z5bv1z9 pair;
  CREATE(sail_int)(&x);
  CREATE(sail_int)(&y);
  CREATE(sail_int)(&result);
  CREATE(lbits)(&address);
  CREATE(ztuple_z8z5izCz0z5bv1z9)(&pair);
  for (unsigned i = 0; i < sizeof dividends / sizeof *dividends; i++) {
    for (unsigned j = 0; j < sizeof divisors / sizeof *divisors; j++) {
      mpz_set_si(x, dividends[i]);
      mpz_set_si(y, divisors[j]);
      zfdiv_int(&result, x, y);
      if (!mpz_fits_slong_p(result) || have_exception) return 2;
      printf("divide %ld %ld %ld\n", dividends[i], divisors[j], mpz_get_si(result));
    }
  }
  for (unsigned enc = 0; enc < 4; enc++) {
    z__ThisInstrEnc = (enum z__InstrEnc)enc;
    zPSTATE.znRW = enc != z__A64;
    zPSTATE.zT = enc == z__T16 || enc == z__T32;
    zPSTATE.zEL = 0;
    zThisInstrLength(&result, UNIT);
    if (!mpz_fits_slong_p(result) || have_exception) return 3;
    printf("width %u %ld\n", enc, mpz_get_si(result));
    for (unsigned i = 0; i < sizeof pcs / sizeof *pcs; i++) {
      z_PC = pcs[i];
      printf("addresses %u %llu", enc, (unsigned long long)z_PC);
      for (unsigned n = 1; n <= 64; n++) {
        mpz_set_ui(x, n);
        zNextInstrAddr(&address, x);
        if (address.len != n || mpz_sgn(*address.bits) < 0 ||
            !mpz_fits_ulong_p(*address.bits) || have_exception || z_PC != pcs[i] ||
            z__ThisInstrEnc != enc) return 4;
        printf(" %lu", mpz_get_ui(*address.bits));
      }
      puts("");
    }
    for (unsigned valid = 0; valid < 2; valid++) {
      const enum zException type = valid ? zException_SupervisorCall : zException_Uncategorizzed;
      zAArch32_ExceptionClass(&pair, type);
      if (!mpz_fits_slong_p(pair.ztup0) || have_exception) return 5;
      printf("il32 %u %u %ld %llu\n", enc, valid, mpz_get_si(pair.ztup0),
             (unsigned long long)pair.ztup1);
      zAArch64_ExceptionClass(&pair, type, 1);
      if (!mpz_fits_slong_p(pair.ztup0) || have_exception || z__ThisInstrEnc != enc) return 6;
      printf("il64 %u %u %ld %llu\n", enc, valid, mpz_get_si(pair.ztup0),
             (unsigned long long)pair.ztup1);
    }
  }
  KILL(ztuple_z8z5izCz0z5bv1z9)(&pair);
  KILL(lbits)(&address);
  KILL(sail_int)(&result);
  KILL(sail_int)(&y);
  KILL(sail_int)(&x);
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 1) return wrapper_probe();
  if (argc != 2 || strcmp(argv[1], "width")) return 7;
  model_init();
  z__InitSystem(UNIT);
  const int status = have_exception ? 8 : live_probe();
  model_fini();
  return status;
}
