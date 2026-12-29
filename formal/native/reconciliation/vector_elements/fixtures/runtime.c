
void normalize_lbits(lbits *rop) {
  /* TODO optimisation: keep a set of masks of various sizes handy */
  mpz_set_ui(sail_lib_tmp1, 1);
  mpz_mul_2exp(sail_lib_tmp1, sail_lib_tmp1, rop->len);
  mpz_sub_ui(sail_lib_tmp1, sail_lib_tmp1, 1);
  mpz_and(*rop->bits, *rop->bits, sail_lib_tmp1);
}

void vector_subrange_lbits(lbits *rop, const lbits op, const sail_int n_mpz, const sail_int m_mpz)
{
  uint64_t n = mpz_get_ui(n_mpz);
  uint64_t m = mpz_get_ui(m_mpz);
  rop->len = n - (m - 1ul);
  mpz_fdiv_q_2exp(*rop->bits, *op.bits, m);
  normalize_lbits(rop);
}

void vector_update_subrange_lbits(lbits *rop, const lbits op, const sail_int n_mpz,
                                  const sail_int m_mpz, const lbits slice)
{
  uint64_t n = mpz_get_ui(n_mpz);
  uint64_t m = mpz_get_ui(m_mpz);
  mpz_set(*rop->bits, *op.bits);
  rop->len = op.len;
  for (uint64_t i = 0; i < n - (m - 1ul); i++) {
    if (mpz_tstbit(*slice.bits, i)) {
      mpz_setbit(*rop->bits, i + m);
    } else {
      mpz_clrbit(*rop->bits, i + m);
    }
  }
}
mach_int CONVERT_OF(mach_int, sail_int)(const sail_int op){return mpz_get_si(op);
}

void CONVERT_OF(sail_int, mach_int)(sail_int *rop,const mach_int op){mpz_set_si(*rop,op);
}

mach_int shl_mach_int(const mach_int op1,const mach_int op2){return op1 << op2;
}

void sail_unsigned(sail_int *rop,const lbits op){mpz_set(*rop,*op.bits);
}

fbits safe_rshift(const fbits x,const fbits n){
            if (n >= 64) { return 0ul; } else { return x >> n; }
}

void CONVERT_OF(lbits, fbits)(lbits *rop,const fbits op,const uint64_t len,const bool direction){
            rop->len = len;
            mpz_set_ui(*rop->bits, op & safe_rshift(UINT64_MAX, 64 - len));
}

void ediv_int(sail_int *rop,const sail_int op1,const sail_int op2){
            if (mpz_sgn(op2) >= 0) { mpz_fdiv_q(*rop, op1, op2); }
            else { mpz_cdiv_q(*rop, op1, op2); }
}
