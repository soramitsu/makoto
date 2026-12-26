/* Observation of the mixed helper operands while the policy object runs. Nothing here is a proof.
 * With MIXED_RUNTIME this text is placed inside an instrumented copy of lib/sail.c.
 * Otherwise it follows the generated model declarations and supplies main:
 *   trial COUNT   reset once, then run the words of runtime_repair_probe.c, one per forked child */
#define MIXED_HELPERS(X) HELPERS
#define MIXED_ENUM(n) MIXED_##n,
#define MIXED_NAME(n) #n,
enum { MIXED_HELPERS(MIXED_ENUM) MIXED_COUNT };
/* calls, calls outside the precondition of the theorem, calls whose result cell is an operand cell */
typedef struct { uint64_t row[MIXED_COUNT][3]; } mixed_table;
extern mixed_table *mixed_seen;

#ifdef MIXED_RUNTIME
mixed_table *mixed_seen;
static void mixed_note(unsigned k, bool inside, bool shared) {
  if (!mixed_seen) return;
  __atomic_fetch_add(&mixed_seen->row[k][0], 1, __ATOMIC_RELAXED);
  if (!inside) __atomic_fetch_add(&mixed_seen->row[k][1], 1, __ATOMIC_RELAXED);
  if (shared) __atomic_fetch_add(&mixed_seen->row[k][2], 1, __ATOMIC_RELAXED);
}
/* The Lean predicate Holds, for a width given by the length field. */
static bool canon(const lbits x) {
  return mpz_sgn(*x.bits) >= 0 && (mpz_sgn(*x.bits) == 0 || mpz_sizeinbase(*x.bits, 2) <= x.len);
}
static bool canonical(const lbits x, const lbits y) {
  return x.len == y.len && canon(x) && canon(y);
}
static bool fits(const mpz_t n) { return mpz_sgn(n) >= 0 && mpz_fits_ulong_p(n); }
/* start + size <= len without wrapping */
static bool window(uint64_t start, uint64_t size, uint64_t len) {
  return start <= len && size <= len - start;
}
#else
#include <signal.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

static uint64_t mixed_next(uint64_t *s) { /* splitmix64 */
  uint64_t z = (*s += UINT64_C(0x9e3779b97f4a7c15));
  z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
  return z ^ (z >> 31);
}

int main(int argc, char **argv) {
  if (argc != 2) return 10;
  const char *names[] = {MIXED_HELPERS(MIXED_NAME)};
  mixed_seen = mmap(NULL, sizeof *mixed_seen, PROT_READ | PROT_WRITE, MAP_ANON | MAP_SHARED, -1, 0);
  if (mixed_seen == MAP_FAILED) return 11;
  model_init();
  if (z__InitSystem(UNIT) != UNIT || have_exception) return 12;
  uint64_t state = 20261222, returned = 0, pending = 0;
  uint64_t *registers[] = {REGS};
  const unsigned count = strtoul(argv[1], NULL, 10);
  for (unsigned i = 0; i < count; ++i) {
    const uint32_t word = ((uint32_t)mixed_next(&state) & ~(UINT32_C(15) << 25)) | (i % 16) << 25;
    const uint64_t seed = mixed_next(&state);
    fflush(NULL);
    const pid_t child = fork();
    if (child < 0) return 13;
    if (!child) {
      uint64_t s = seed;
      if (!freopen("/dev/null", "w", stderr) || !freopen("/dev/null", "w", stdout)) _exit(9);
      alarm(20);
      for (unsigned r = 0; r < sizeof registers / sizeof *registers; ++r) *registers[r] = mixed_next(&s);
      for (unsigned b = 0; b < 4; ++b) write_mem(b, (word >> (8 * b)) & 255);
      zstep_model(UNIT);
      _exit(have_exception ? 8 : 0);
    }
    int status;
    if (waitpid(child, &status, 0) != child || !WIFEXITED(status)) return 14;
    if (WEXITSTATUS(status) == 0) ++returned;
    else if (WEXITSTATUS(status) == 8) ++pending;
    else return 15;
  }
  printf("words %u returned %llu pending %llu\n", count, (unsigned long long)returned,
         (unsigned long long)pending);
  for (unsigned k = 0; k < MIXED_COUNT; ++k)
    printf("%s %llu %llu %llu\n", names[k], (unsigned long long)mixed_seen->row[k][0],
           (unsigned long long)mixed_seen->row[k][1], (unsigned long long)mixed_seen->row[k][2]);
  model_fini();
  return fflush(stdout) != 0;
}
#endif
