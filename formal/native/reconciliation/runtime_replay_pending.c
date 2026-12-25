/* Follows the generated model declarations (runtime_replay_pending.py supplies them and REGS).
 *   trial scan COUNT        words of runtime_repair_probe.c that return with an exception pending
 *   trial word HEX SEED     one word after reset with the register bank drawn from SEED
 *   trial zero HEX          the same with all registers zero
 * Output for a word: index, word, seed, pending flag, kind, throw location, PC, instruction, EL. */
#include <inttypes.h>
#include <signal.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>
extern struct zexception *current_exception;
extern sail_string *throw_location;

static uint64_t replay_next(uint64_t *s) { /* splitmix64, as in runtime_repair_probe.c */
  uint64_t z = (*s += UINT64_C(0x9e3779b97f4a7c15));
  z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
  return z ^ (z >> 31);
}

static void replay_step(unsigned index, uint32_t word, uint64_t seed, bool zero, bool always) {
  uint64_t *registers[] = {REGS};
  uint64_t s = seed;
  for (unsigned r = 0; r < sizeof registers / sizeof *registers; ++r)
    *registers[r] = zero ? 0 : replay_next(&s);
  for (unsigned b = 0; b < 4; ++b) write_mem(b, (word >> (8 * b)) & 255);
  zstep_model(UNIT);
  if (!have_exception && !always) return;
  static const char *kinds[] = {KINDS};
  const char *text = "-";
  if (have_exception && current_exception->kind == Kind_zError_ImplementationDefined)
    text = current_exception->variants.zError_ImplementationDefined;
  if (have_exception && current_exception->kind == Kind_zError_See)
    text = current_exception->variants.zError_See;
  printf("%u %08" PRIx32 " %016" PRIx64 " %d %s %s [%s] pc %016" PRIx64 " instr %08" PRIx64 " el %u esr3 %016" PRIx64 "\n",
         index, word, seed, have_exception, have_exception ? kinds[current_exception->kind] : "-",
         have_exception && throw_location && *throw_location ? *throw_location : "-", text,
         (uint64_t)z_PC, (uint64_t)z__ThisInstr, (unsigned)zPSTATE.zEL, (uint64_t)zESR_EL3.zbits);
  fflush(stdout);
}

int main(int argc, char **argv) {
  if (argc < 3) return 10;
  model_init();
  if (z__InitSystem(UNIT) != UNIT || have_exception) return 12;
  if (!strcmp(argv[1], "scan")) {
    uint64_t state = 20261222;
    const unsigned count = strtoul(argv[2], NULL, 10);
    for (unsigned i = 0; i < count; ++i) {
      const uint32_t word =
          ((uint32_t)replay_next(&state) & ~(UINT32_C(15) << 25)) | (i % 16) << 25;
      const uint64_t seed = replay_next(&state);
      fflush(NULL);
      const pid_t child = fork();
      if (child < 0) return 13;
      if (!child) {
        if (!freopen("/dev/null", "w", stderr)) _exit(9);
        alarm(20);
        replay_step(i, word, seed, false, false);
        _exit(0);
      }
      int status;
      if (waitpid(child, &status, 0) != child || !WIFEXITED(status) || WEXITSTATUS(status)) return 14;
    }
    printf("scanned %u\n", count);
    return fflush(stdout) != 0;
  }
  const uint32_t word = strtoul(argv[2], NULL, 16);
  if (!strcmp(argv[1], "word") && argc == 4) replay_step(0, word, strtoull(argv[3], NULL, 16), false, true);
  else if (!strcmp(argv[1], "zero")) replay_step(0, word, 0, true, true);
  else return 11;
  return fflush(stdout) != 0;
}
