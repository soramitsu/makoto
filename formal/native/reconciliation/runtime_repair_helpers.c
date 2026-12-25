/* Linked test of the fixed-width runtime helpers. It is a test on listed operands, not a proof.
 * Expected values are computed bit by bit or with 128-bit integers, without calling a helper.
 *   trial valid       operands inside every precondition of RuntimeRepairFixed
 *   trial rows        operands and results compared with the Lean definitions
 *   trial NAME        one operand outside a precondition (RuntimeRepairDefects)
 * The last form prints raw results: the C behaviour is undefined for most of them. */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "sail.h"

uint64_t bzhi_u64(uint64_t, uint64_t);
typedef unsigned __int128 wide;
static uint64_t cases, errors;

static uint64_t low(uint64_t x, unsigned w) {
  return (uint64_t)((wide)x & (((wide)1 << w) - 1));
}
static void expect(bool ok, const char *name, uint64_t a, uint64_t b, uint64_t c) {
  ++cases;
  if (!ok && errors++ < 4)
    printf("mismatch %s %" PRIx64 " %" PRIx64 " %" PRIx64 "\n", name, a, b, c);
}
static void small(sbits r, uint64_t len, uint64_t bits, const char *name, sbits a, sbits b) {
  expect(r.len == len && r.bits == bits, name, a.bits, b.bits, a.len);
}

static unsigned samples(uint64_t *out, unsigned w) {
  const uint64_t base[] = {0, 1, 2, UINT64_MAX, UINT64_C(0x8000000000000000),
                           UINT64_C(0x5555555555555555), UINT64_C(0x0123456789abcdef),
                           UINT64_C(0xfedcba9876543210)};
  unsigned n = 0;
  for (unsigned i = 0; i < sizeof base / sizeof *base; ++i) out[n++] = low(base[i], w);
  out[n++] = w ? (uint64_t)((wide)1 << (w - 1)) : 0;
  return n;
}

static void vectors(void) {
  uint64_t x[16], y[16];
  lbits big;
  CREATE(lbits)(&big);
  for (unsigned w = 0; w <= 64; ++w) {
    unsigned n = samples(x, w);
    for (unsigned i = 0; i < n; ++i) {
      sbits a = CONVERT_OF(sbits, fbits)(x[i], w, true);
      small(a, w, x[i], "sbits_of_fbits", a, a);
      expect(CONVERT_OF(fbits, sbits)(a, true) == x[i], "fbits_of_sbits", x[i], w, 0);
      const uint64_t dirty = x[i] | (w < 64 ? UINT64_MAX << w : 0);
      CONVERT_OF(lbits, fbits)(&big, dirty, w, true);
      expect(big.len == w && !mpz_cmp_ui(*big.bits, x[i]), "lbits_of_fbits", dirty, w, 0);
      CONVERT_OF(lbits, sbits)(&big, (sbits){w, dirty}, true);
      expect(big.len == w && !mpz_cmp_ui(*big.bits, x[i]), "lbits_of_sbits", dirty, w, 0);
      if (w) {
        expect(bzhi_u64(dirty, w) == x[i], "bzhi_u64", dirty, w, 0);
        small(not_sbits(a), w, low(~x[i], w), "not_sbits", a, a);
      }
      for (unsigned j = 0; j < n; ++j) {
        sbits b = {w, x[j]};
        small(xor_sbits(a, b), w, (a.bits & ~b.bits) | (~a.bits & b.bits), "xor_sbits", a, b);
        small(or_sbits(a, b), w, a.bits + b.bits - (a.bits & b.bits), "or_sbits", a, b);
        small(and_sbits(a, b), w, a.bits - (a.bits & ~b.bits), "and_sbits", a, b);
        bool same = true;
        for (unsigned k = 0; k < w; ++k) same &= !(((a.bits >> k) ^ (b.bits >> k)) & 1);
        expect(eq_sbits(a, b) == same, "eq_sbits", a.bits, b.bits, w);
        expect(neq_sbits(a, b) == !same, "neq_sbits", a.bits, b.bits, w);
        if (w) {
          wide modulus = (wide)1 << w;
          small(add_sbits(a, b), w, (uint64_t)(((wide)a.bits + b.bits) % modulus), "add_sbits", a, b);
          small(sub_sbits(a, b), w, (uint64_t)((modulus + a.bits - b.bits) % modulus), "sub_sbits", a, b);
        }
      }
      for (unsigned v = 0; v < 64 && w + v <= 64; ++v) {
        unsigned m = samples(y, v);
        for (unsigned j = 0; j < m; ++j) {
          sbits b = {v, y[j]};
          uint64_t want = (uint64_t)(((wide)x[i] << v) + y[j]);
          small(append_ss(a, b), w + v, want, "append_ss", a, b);
          small(append_fs(x[i], w, b), w + v, want, "append_fs", a, b);
          small(append_sf(a, y[j], v), w + v, want, "append_sf", a, b);
        }
      }
    }
  }
  KILL(lbits)(&big);
}

static void words(void) {
  uint64_t x[16];
  unsigned n = samples(x, 64);
  for (unsigned i = 0; i < n; ++i) {
    for (uint64_t k = 0; k <= 130; ++k)
      expect(safe_rshift(x[i], k) == (k < 64 ? (uint64_t)((wide)x[i] / ((wide)1 << k)) : 0),
             "safe_rshift", x[i], k, 0);
    expect(safe_rshift(x[i], UINT64_MAX) == 0, "safe_rshift", x[i], UINT64_MAX, 0);
    for (unsigned k = 0; k < 64; ++k) {
      int64_t v = (int64_t)x[i];
      wide width = (wide)1 << k;
      __int128 q = v / (__int128)width;
      if (v < 0 && v % (__int128)width) --q;
      expect(shr_mach_int(v, k) == (int64_t)q, "shr_mach_int", x[i], k, 0);
      if (v >= 0 && (wide)v * width < (wide)1 << 63)
        expect(shl_mach_int(v, k) == (int64_t)((wide)v * width), "shl_mach_int", x[i], k, 0);
      for (unsigned b = 0; b < 2; ++b) {
        uint64_t want = 0;
        for (unsigned j = 0; j < 64; ++j)
          want += (uint64_t)(j == k ? b : (x[i] >> j) & 1) << j;
        expect(update_fbits(x[i], k, b) == want, "update_fbits", x[i], k, b);
      }
    }
  }
  /* The only operands used by the generated model. */
  expect(update_fbits(0, 0, 0) == 0 && update_fbits(0, 0, 1) == 1, "update_site", 0, 0, 0);
  for (unsigned a = 0; a < 2; ++a)
    for (unsigned b = 0; b < 2; ++b) expect(eq_bit(a, b) == (a + b != 1), "eq_bit", a, b, 0);
}

/* Operands and results for the generated Lean table. Every operand here has defined C behaviour. */
static void row(const char *name, sbits a, sbits b, sbits r) {
  printf("%s %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", name,
         a.len, a.bits, b.len, b.bits, r.len, r.bits);
}
static sbits word(uint64_t x) { return (sbits){0, x}; }
static void rows(void) {
  const uint64_t width[] = {0, 1, 5, 32, 63, 64}, count[] = {0, 1, 31, 63}, x[] = {
      1, UINT64_C(0x8000000000000000), UINT64_C(0xfedcba9876543210)};
  for (unsigned i = 0; i < 6; ++i)
    for (unsigned j = 0; j < 3; ++j) {
      const uint64_t w = width[i];
      sbits a = {w, x[j]}, b = {w, x[(j + 1) % 3]};
      lbits big;
      CREATE(lbits)(&big);
      CONVERT_OF(lbits, fbits)(&big, a.bits, w, true);
      row("longWord", a, a, (sbits){big.len, mpz_get_ui(*big.bits)});
      KILL(lbits)(&big);
      row("sbitsOfFbits", a, a, CONVERT_OF(sbits, fbits)(a.bits, w, true));
      row("xorSbits", a, b, xor_sbits(a, b));
      row("orSbits", a, b, or_sbits(a, b));
      row("andSbits", a, b, and_sbits(a, b));
      row("eqSbits", a, b, word(eq_sbits(a, b)));
      row("neqSbits", a, b, word(neq_sbits(a, b)));
      if (w) {
        row("bzhi", a, a, (sbits){w, bzhi_u64(a.bits, w)});
        row("notSbits", a, a, not_sbits(a));
        row("addSbits", a, b, add_sbits(a, b));
        row("subSbits", a, b, sub_sbits(a, b));
      }
      if (w < 64) {
        row("appendSS", b, a, append_ss(b, a));
        row("appendFS", b, a, append_fs(b.bits, b.len, a));
        row("appendSF", b, a, append_sf(b, a.bits, a.len));
      }
    }
  for (unsigned i = 0; i < 4; ++i)
    for (unsigned j = 0; j < 3; ++j) {
      const uint64_t n = count[i];
      row("safeRshift", word(x[j]), word(n), word(safe_rshift(x[j], n)));
      row("safeRshift", word(x[j]), word(n + 64), word(safe_rshift(x[j], n + 64)));
      row("shrMach", word(x[j]), word(n), word((uint64_t)shr_mach_int((int64_t)x[j], n)));
      if (n < 63) row("shlMach", word(1), word(n + j), word((uint64_t)shl_mach_int(1, n + j)));
      for (uint64_t bit = 0; bit < 4; ++bit)
        row("updateFbits", (sbits){bit, x[j]}, word(n), word(update_fbits(x[j], n, bit)));
    }
  for (unsigned i = 0; i < 4; ++i) row("eqBit", word(i & 1), word(i >> 1), word(eq_bit(i & 1, i >> 1)));
  row("undefinedSbits", word(0), word(0), undefined_sbits());
}

static void show(sbits r) { printf("%" PRIu64 " %" PRIx64 "\n", r.len, r.bits); }

int main(int argc, char **argv) {
  if (argc != 2) return 2;
  const char *k = argv[1];
  const sbits empty = undefined_sbits(), full = {64, UINT64_C(0x0123456789abcdef)};
  if (!strcmp(k, "valid")) {
    vectors();
    words();
    printf("valid %" PRIu64 " %" PRIu64 "\n", cases, errors);
  } else if (!strcmp(k, "rows")) rows();
  else if (!strcmp(k, "bzhi-empty")) printf("%" PRIx64 "\n", bzhi_u64(UINT64_MAX, 0));
  else if (!strcmp(k, "not-empty")) show(not_sbits(empty));
  else if (!strcmp(k, "add-empty")) show(add_sbits(empty, empty));
  else if (!strcmp(k, "sub-empty")) show(sub_sbits(empty, empty));
  else if (!strcmp(k, "append-ss-64")) show(append_ss(empty, full));
  else if (!strcmp(k, "append-fs-64")) show(append_fs(0, 0, full));
  else if (!strcmp(k, "append-sf-64")) show(append_sf(empty, full.bits, 64));
  else if (!strcmp(k, "update-clear")) printf("%" PRIx64 "\n", update_fbits(1, 0, 0));
  else if (!strcmp(k, "undefined-width")) show(empty);
  else if (!strcmp(k, "equal-lengths"))
    printf("%d\n", eq_sbits((sbits){1, 1}, (sbits){2, 1}));
  else if (!strcmp(k, "long-65")) {
    lbits big;
    CREATE(lbits)(&big);
    CONVERT_OF(lbits, fbits)(&big, UINT64_MAX, 65, true);
    printf("%" PRIu64 " %" PRIx64 "\n", (uint64_t)big.len, (uint64_t)mpz_get_ui(*big.bits));
    KILL(lbits)(&big);
  } else return 3;
  return fflush(stdout) != 0;
}
