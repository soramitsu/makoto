/* Observation of helper operands while the policy object runs. Nothing here is a proof.
 * With REPAIR_RUNTIME this text is placed inside an instrumented copy of lib/sail.c.
 * Otherwise it follows the generated model declarations and supplies main:
 *   trial COUNT   reset once, then run one generated A64 word per forked child
 * Children write to one shared table, so a failing word keeps its earlier counts. */
#define REPAIR_HELPERS(X) \
  X(bzhi_u64) X(safe_rshift) X(append_sf) X(append_fs) X(append_ss) X(eq_sbits) X(neq_sbits) \
  X(not_sbits) X(xor_sbits) X(or_sbits) X(and_sbits) X(add_sbits) X(sub_sbits) \
  X(shl_mach_int) X(shr_mach_int) X(update_fbits) X(undefined_sbits) X(eq_bit) \
  X(fbits_of_sbits) X(sbits_of_fbits) X(lbits_of_fbits) X(lbits_of_sbits)
#define REPAIR_ENUM(n) REPAIR_##n,
#define REPAIR_NAME(n) #n,
enum { REPAIR_HELPERS(REPAIR_ENUM) REPAIR_COUNT };
/* calls, operands outside the precondition, operands with bits above their length */
typedef struct { uint64_t row[REPAIR_COUNT][3]; } repair_table;
extern repair_table *repair_seen;

#ifdef REPAIR_RUNTIME
repair_table *repair_seen;
static void repair_note(unsigned k, bool inside, bool clean) {
  if (!repair_seen) return;
  ++repair_seen->row[k][0];
  repair_seen->row[k][1] += !inside;
  repair_seen->row[k][2] += !clean;
}
static bool repair_clean(uint64_t bits, uint64_t len) {
  return len <= 64 && (len == 64 || !(bits >> len));
}
#else
#include <signal.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

static uint64_t repair_next(uint64_t *s) { /* splitmix64 */
  uint64_t z = (*s += UINT64_C(0x9e3779b97f4a7c15));
  z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
  return z ^ (z >> 31);
}

int main(int argc, char **argv) {
  if (argc != 2) return 10;
  const char *names[] = {REPAIR_HELPERS(REPAIR_NAME)};
  repair_seen = mmap(NULL, sizeof *repair_seen, PROT_READ | PROT_WRITE,
                     MAP_ANON | MAP_SHARED, -1, 0);
  if (repair_seen == MAP_FAILED) return 11;
  model_init();
  if (z__InitSystem(UNIT) != UNIT || have_exception) return 12;
  uint64_t state = 20261222, ended[4] = {0};
  uint64_t *registers[] = {REGS};
  const unsigned count = strtoul(argv[1], NULL, 10);
  for (unsigned i = 0; i < count; ++i) {
    /* Bits 28:25 select the A64 encoding group. Each group gets the same number of words. */
    const uint32_t word = ((uint32_t)repair_next(&state) & ~(UINT32_C(15) << 25)) | (i % 16) << 25;
    const uint64_t seed = repair_next(&state);
    fflush(NULL);
    const pid_t child = fork();
    if (child < 0) return 13;
    if (!child) {
      uint64_t s = seed;
      if (!freopen("/dev/null", "w", stderr) || !freopen("/dev/null", "w", stdout)) _exit(9);
      signal(SIGALRM, SIG_DFL);
      alarm(20);
      for (unsigned r = 0; r < sizeof registers / sizeof *registers; ++r)
        *registers[r] = repair_next(&s);
      for (unsigned b = 0; b < 4; ++b) write_mem(b, (word >> (8 * b)) & 255);
      zstep_model(UNIT);
      _exit(have_exception ? 8 : 0);
    }
    int status;
    if (waitpid(child, &status, 0) != child) return 14;
    ++ended[WIFSIGNALED(status) ? 3 : WEXITSTATUS(status) == 0 ? 0
            : WEXITSTATUS(status) == 8 ? 1 : 2];
    if (WIFEXITED(status) && WEXITSTATUS(status) == 9) return 15;
  }
  printf("words %u returned %llu exception %llu exit %llu signal %llu\n", count,
         (unsigned long long)ended[0], (unsigned long long)ended[1],
         (unsigned long long)ended[2], (unsigned long long)ended[3]);
  for (unsigned k = 0; k < REPAIR_COUNT; ++k)
    printf("%s %llu %llu %llu\n", names[k], (unsigned long long)repair_seen->row[k][0],
           (unsigned long long)repair_seen->row[k][1], (unsigned long long)repair_seen->row[k][2]);
  return fflush(stdout) != 0;
}
#endif
