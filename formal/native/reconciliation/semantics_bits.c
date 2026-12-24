/* Link against the same policy object and all six runtime sources.
 * Return codes identify the first failed primitive, even with NDEBUG. */
#include <inttypes.h>
#include <stdio.h>
#include "sail.h"

static void fill_word(lbits *d, uint64_t u, uint64_t w) {
  RECREATE(lbits)(d);
  CONVERT_OF(lbits, fbits)(d, u, w, true);
}

int main(void) {
  uint64_t errors = 0, total = 0;
  for (uint64_t n = 0; n < 64; ++n) {
    uint64_t mask = UINT64_C(1) << n;
    uint64_t inputs[] = {0, mask, ~mask, UINT64_MAX};
    for (unsigned i = 0; i < 4; ++i) {
      for (uint64_t b = 0; b < 2; ++b) {
        uint64_t want = (inputs[i] & ~mask) | (b << n);
        errors += update_fbits(inputs[i], n, b) != want;
        ++total;
      }
    }
  }
  printf("fixed %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", total, errors, update_fbits(1,0,0));
  lbits x, y, z;
  CREATE(lbits)(&x);
  CREATE(lbits)(&y);
  CREATE(lbits)(&z);
  mpz_t *px = x.bits, *py = y.bits, *pz = z.bits;
  if (px == py || py == pz || pz == px) return 1;
  sail_int width, n, len;
  mpz_inits(width,n,len,NULL);
  mpz_set_ui(width,8);
  mpz_set_ui(len,3);
  uint64_t calls = 0;
  for (uint64_t a = 0; a < 256; ++a) {
    fill_word(&x,a,8);
    for (uint64_t b = 0; b < 8; ++b) {
      fill_word(&y,b,3);
      append(&z,x,y);
      if (z.len != 11 || mpz_cmp_ui(*z.bits, (a<<3)|b)) return 2;
      ++calls;
      for (unsigned i = 0; i <= 5; ++i) {
        mpz_set_ui(n,i);
        uint64_t want = (a & ~(UINT64_C(7)<<i)) | (b<<i);
        set_slice(&z,width,len,x,n,y);
        if (z.len != 8 || mpz_cmp_ui(*z.bits,want)) return 3;
        fill_word(&z,a,8);
        set_slice(&z,width,len,z,n,y);
        if (z.len != 8 || mpz_cmp_ui(*z.bits,want)) return 4;
        calls += 2;
      }
    }
    for (unsigned i = 0; i <= 9; ++i) {
      mpz_set_ui(n,i);
      arith_shiftr(&z,x,n);
      unsigned shift = i > 8 ? 8 : i;
      uint64_t want = (a>>shift) | ((a & 128) ? (UINT64_C(255) << (8-shift)) & 255 : 0);
      if (z.len != 8 || mpz_cmp_ui(*z.bits,want)) return 5;
      ++calls;
      if (i < 8) {
        for (unsigned bit = 0; bit <= 1; ++bit) {
          want = (a & ~(UINT64_C(1)<<i)) | ((uint64_t)bit<<i);
          update_lbits(&z,x,n,bit);
          if (z.len != 8 || mpz_cmp_ui(*z.bits,want)) return 6;
          fill_word(&z,a,8);
          update_lbits(&z,z,n,bit);
          if (z.len != 8 || mpz_cmp_ui(*z.bits,want)) return 7;
          calls += 2;
        }
      }
    }
    fill_word(&z,a,8);
    append_64(&z,z,~a);
    if (z.len != 72 || mpz_get_ui(*z.bits) != ~a || mpz_cmp_ui(*x.bits,a)) return 8;
    mpz_fdiv_q_2exp(*z.bits,*z.bits,64);
    if (mpz_cmp_ui(*z.bits,a)) return 9;
    ++calls;
    if (px != x.bits || py != y.bits || pz != z.bits) return 10;
  }
  KILL(lbits)(&z);
  KILL(lbits)(&y);
  KILL(lbits)(&x);
  mpz_clears(width,n,len,NULL);
  printf("long %" PRIu64 "\n",calls);
  return 0;
}
