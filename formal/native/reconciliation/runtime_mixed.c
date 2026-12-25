/* Linked test of the multiple-precision runtime helpers. It is a test on listed operands, not a proof.
 * Each input line is
 *   HELPER ALIAS WORD LENR LENA LENB R A B I J
 * with hexadecimal numbers, the last five signed. R, A and B are the cells of three descriptors, I and
 * J of two sail_ints. ALIAS 1 passes the descriptor A as the result, 2 passes B, 0 a separate one.
 * Each output line is LEN SCALAR R A B I J after the call. The expected values are not known here. */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "sail.h"

uint64_t sail_int_get_ui(const mpz_t);

static void number(mpz_t x) {
  char text[4096];
  if (scanf("%4095s", text) != 1 || mpz_set_str(x, text, 16)) exit(3);
}

int main(void) {
  char name[32];
  unsigned alias;
  uint64_t word, lr, la, lb;
  lbits r, a, b;
  sail_int i, j;
  setup_library();
  CREATE(lbits)(&r);
  CREATE(lbits)(&a);
  CREATE(lbits)(&b);
  CREATE(sail_int)(&i);
  CREATE(sail_int)(&j);
  while (scanf("%31s %u %" SCNx64 " %" SCNx64 " %" SCNx64 " %" SCNx64, name, &alias, &word, &lr, &la,
               &lb) == 6) {
    number(*r.bits);
    number(*a.bits);
    number(*b.bits);
    number(i);
    number(j);
    r.len = lr;
    a.len = la;
    b.len = lb;
    lbits *const o = alias == 0 ? &r : alias == 1 ? &a : alias == 2 ? &b : NULL;
    if (!o) return 4;
    /* A sail_int is an mpz_t, so the cell of the result descriptor also serves as one. */
    sail_int *const oi = o->bits;
    uint64_t scalar = 0;
    const uint64_t before = o->len;
#define IS(x) (!strcmp(name, #x))
    if (IS(sailIntGetUi)) scalar = sail_int_get_ui(i);
    else if (IS(machOfInt)) scalar = CONVERT_OF(mach_int, sail_int)(i);
    else if (IS(intOfMach)) CONVERT_OF(sail_int, mach_int)(oi, word);
    else if (IS(fbitsOfLbits)) scalar = CONVERT_OF(fbits, lbits)(a, true);
    else if (IS(sbitsOfLbits)) {
      const sbits s = CONVERT_OF(sbits, lbits)(a, true);
      scalar = s.bits;
      if (s.len != a.len) return 5;
    } else if (IS(lbitsOfFbits)) CONVERT_OF(lbits, fbits)(o, word, lb, true);
    else if (IS(lbitsOfSbits)) CONVERT_OF(lbits, sbits)(o, (sbits){.len = lb, .bits = word}, true);
    else if (IS(copyLbits)) COPY(lbits)(o, a);
    else if (IS(sailUnsigned)) sail_unsigned(oi, a);
    else if (IS(sailSigned)) sail_signed(oi, a);
    else if (IS(lengthLbits)) length_lbits(oi, a);
    else if (IS(addBits)) add_bits(o, a, b);
    else if (IS(subBits)) sub_bits(o, a, b);
    else if (IS(addBitsInt)) add_bits_int(o, a, i);
    else if (IS(subBitsInt)) sub_bits_int(o, a, i);
    else if (IS(andBits)) and_bits(o, a, b);
    else if (IS(orBits)) or_bits(o, a, b);
    else if (IS(xorBits)) xor_bits(o, a, b);
    else if (IS(notBits)) not_bits(o, a);
    else if (IS(eqBits)) scalar = eq_bits(a, b);
    else if (IS(zeros)) zeros(o, i);
    else if (IS(zeroExtend)) zero_extend(o, a, i);
    else if (IS(signExtend)) sign_extend(o, a, i);
    else if (IS(truncate)) sail_truncate(o, a, i);
    else if (IS(append)) append(o, a, b);
    else if (IS(append64)) append_64(o, a, word);
    else if (IS(access)) scalar = bitvector_access(a, i);
    else if (IS(updateLbits)) update_lbits(o, a, i, word);
    else if (IS(subrange)) vector_subrange_lbits(o, a, i, j);
    else if (IS(slice)) slice(o, a, i, j);
    else if (IS(setSlice)) set_slice(o, i, j, a, i, b);
    else if (IS(updateSubrange)) vector_update_subrange_lbits(o, a, i, j, b);
    else if (IS(shiftl)) shiftl(o, a, i);
    else if (IS(shiftr)) shiftr(o, a, i);
    else if (IS(neqBits)) scalar = neq_bits(a, b);
    else if (IS(undefinedLbits)) UNDEFINED(lbits)(o, i);
    else if (IS(arithShiftr)) arith_shiftr(o, a, i);
    else if (IS(replicateBits)) replicate_bits(o, a, i);
    else if (IS(getSliceInt)) get_slice_int(o, i, *b.bits, j);
    else if (IS(setSliceInt)) set_slice_int(oi, i, j, i, a);
    else return 6;
    /* A helper for sail_int results has no length to write. */
    if ((IS(intOfMach) || IS(sailUnsigned) || IS(sailSigned) || IS(lengthLbits) || IS(setSliceInt)) && o->len != before) return 7;
    gmp_printf("%" PRIx64 " %" PRIx64 " %Zx %Zx %Zx %Zx %Zx\n", o->len, scalar, *r.bits, *a.bits, *b.bits,
               i, j);
  }
  if (!feof(stdin)) return 8;
  KILL(lbits)(&r);
  KILL(lbits)(&a);
  KILL(lbits)(&b);
  KILL(sail_int)(&i);
  KILL(sail_int)(&j);
  cleanup_library();
  return fflush(stdout) != 0;
}
