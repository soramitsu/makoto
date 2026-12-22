/* Appended only to the private instrumented model, after all original
   definitions and the callback macros have been closed. */
#undef main
static unsigned scenario, attempts;
static uint64_t opcode;

static void event(const char *name, unsigned count, const uint64_t *args) {
  printf("event %s", name);
  for (unsigned i = 0; i < count; i++) printf(" %llu", (unsigned long long)args[i]);
  printf("\n");
}

static void interrupt_probe(void) {
  if (scenario == 4 || scenario == 5) {
    zError_SError(current_exception, scenario == 4);
    have_exception = true;
  }
  if (scenario == 6) {
    zError_ReservedEncoding(current_exception, UNIT);
    have_exception = true;
  }
}

static void dispatch_probe(void) {
  printf("attempt %ld %d %llu %llu %d\n", mpz_get_si(zSEE), (int)z__ThisInstrEnc,
         (unsigned long long)z__ThisInstr, (unsigned long long)z__currentCond,
         (int)zBranchtypetaken);
  attempts++;
  if (scenario == 1) {
    z_PC = UINT64_C(0xfedcba9876543210);
    z__BranchTaken = true;
  }
  if ((scenario == 2 && attempts == 1) || scenario == 3) {
    mpz_set_si(zSEE, 221);
    zError_See(current_exception, "probe");
    have_exception = true;
  }
#ifdef TOP_REPAIRED
  if (scenario == 10) {
    zError_SError(current_exception, true);
    have_exception = true;
  }
#endif
}

static int trial(unsigned i, uint64_t pc, uint64_t word) {
  scenario = i;
  attempts = 0;
  opcode = word;
  z_PC = pc;
  zEDESR.zbits = 0;
  zPSTATE.znRW = (i == 5 || i == 7 || i == 8 || i == 9);
  zPSTATE.zT = (i == 5 || i == 7 || i == 8);
  zPSTATE.zIT = 0;
  z__emulator_termination_opcode.kind = Kind_zNonezIbzK;
  zBranchtypetaken = zBranchType_RESET;
  zBTypeNext = zPSTATE.zBTYPE = 0;
  z__BranchTaken = false;
  zShouldAdvanceIT = zShouldAdvanceSS = false;
  have_exception = false;
  mpz_set_si(zSEE, 7);
  printf("begin %u %llu %llu\n", i, (unsigned long long)pc, (unsigned long long)word);
  zstep_model(UNIT);
  if (have_exception) {
    if (i != 6 || current_exception->kind != Kind_zError_ReservedEncoding) return 1;
    printf("escape 5 0\n");
  } else {
    printf("end %llu %ld\n", (unsigned long long)z_PC, mpz_get_si(zSEE));
  }
  return 0;
}

int main(void) {
  model_init();
#ifdef TOP_REPAIRED
  unsigned count = 11;
#else
  unsigned count = 10;
#endif
  for (unsigned i = 0; i < count; i++) {
    uint64_t pc = (i == 0 || i == 8) ? UINT64_C(0xfffffffffffffffc) : UINT64_C(4096);
    uint64_t word = i == 7 ? UINT64_C(0x1234) : (i == 8 ? UINT64_C(0xe800) : UINT64_C(0xdeadbeef));
    if (trial(i, pc, word)) return 1;
  }
  have_exception = false;
  model_fini();
  return 0;
}
