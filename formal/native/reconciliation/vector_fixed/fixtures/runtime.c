void real_power(void) {
  int64_t exp_si = mpz_get_si(exp);
  mpz_set_ui(mpq_numref(*rop), 1)
  mpz_set_ui(mpq_denref(*rop), 1)
  mpq_set(b, base)
  pexp = llabs(exp_si)
  while (pexp != 0)
  if (pexp & 1)
  mpq_mul(*rop, *rop, b)
  pexp -= 1
  mpq_mul(b, b, b)
  pexp >>= 1
  if (exp_si < 0)
  mpq_inv(*rop, *rop)
}

void round_down(void) {
  mpz_fdiv_q(*rop, mpq_numref(op), mpq_denref(op))
}

void get_slice_int(void) {
  mpz_set_ui(*rop->bits, 0ul)
  i = 0; i < len; i++
  mpz_tstbit(n, i + start)) mpz_setbit(*rop->bits, i)
}

void update_lbits(void) {
  if (bit == UINT64_C(0))
  mpz_clrbit(*rop->bits, n)
  mpz_setbit(*rop->bits, n)
}

void to_real(void) {
  mpq_set_z(*rop, op)
  mpq_canonicalize(*rop)
}

void pow2(void) {
  mpz_init_set_ui(base, 2ul)
  mpz_pow_ui(*rop, base, exp_ui)
}

void gt_real(void) {
  mpq_cmp(op1, op2) > 0
}

void EQUAL(real)(void) {
  mpq_cmp(op1, op2) == 0
}

void neg_real(void) {
  mpq_neg(*rop, op)
}

void CONVERT_OF(real, sail_string)(void) {
  gmp_sscanf
  mpz_ui_pow_ui
  mpq_canonicalize
  mpq_add(*rop, *rop, sail_lib_tmp_real)
}

void mult_real(void) {
  mpq_mul(*rop, op1, op2)
}

void sub_real(void) {
  mpq_sub(*rop, op1, op2)
}

void add_real(void) {
  mpq_add(*rop, op1, op2)
}
