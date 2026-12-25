/- The multiple-precision helpers of the pinned Sail runtime, with their C text.

   An mpz_t is modelled as a cell holding an unbounded Int. The section "GMP" defines
   each operation the helpers use from its description in the GMP manual. That GMP
   behaves like these definitions is a trusted assumption, and so is the reading of the
   quoted C as the definitions below it. The driver checks the quotations against the
   pinned file and replays compiled results through the definitions.

   LP64 is assumed: unsigned long, mp_bitcnt_t and uint64_t are 64 bits. Allocation
   succeeds. `none` stands for a failed assert, a loop that does not end, or a result the
   manual does not specify. -/
namespace NiuePay.RuntimeMixed
set_option autoImplicit false

abbrev U64 := BitVec 64

/-! ## GMP -/

/-- mpz_get_ui: "If op is too big to fit an unsigned long then just the least significant
    bits that do fit are returned. The sign of op is ignored, only the absolute value is used." -/
def getUi (x : Int) : U64 := BitVec.ofNat 64 x.natAbs
/-- mpz_get_si: "If op fits into a signed long int return the value of op." The rest of the
    description does not fix a useful value, so it is left unspecified here. -/
def getSi (x : Int) : Option U64 :=
  if -2^63 ≤ x ∧ x < 2^63 then some (BitVec.ofInt 64 x) else none
/-- mpz_set_ui and mpz_init_set_ui -/
def setUi (x : U64) : Int := (x.toNat : Int)
/-- mpz_set_si and mpz_init_set_si -/
def setSi (x : U64) : Int := x.toInt
/-- mpz_mul_2exp: "op1 times 2 raised to op2". -/
def mul2exp (x : Int) (n : U64) : Int := x * ((2 ^ n.toNat : Nat) : Int)
/-- mpz_fdiv_q_2exp: the quotient by 2 raised to b, rounded towards minus infinity. -/
def fdiv2exp (x : Int) (n : U64) : Int := x.fdiv ((2 ^ n.toNat : Nat) : Int)
/-- mpz_tdiv_q_2exp: the quotient by 2 raised to b, rounded towards zero. -/
def tdiv2exp (x : Int) (n : U64) : Int := x.tdiv ((2 ^ n.toNat : Nat) : Int)

/-- mpz_tstbit. The logical functions "behave as if twos complement arithmetic were used". -/
def tstbit : Int → Nat → Bool
  | .ofNat m, i => m.testBit i
  | .negSucc m, i => !m.testBit i
/-- mpz_and -/
def land : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (m - (m &&& n))
  | .negSucc m, .ofNat n => .ofNat (n - (n &&& m))
  | .negSucc m, .negSucc n => .negSucc (m ||| n)
/-- mpz_ior -/
def lor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (n - (n &&& m))
  | .negSucc m, .ofNat n => .negSucc (m - (m &&& n))
  | .negSucc m, .negSucc n => .negSucc (m &&& n)
/-- mpz_xor -/
def lxor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)
/-- mpz_setbit -/
def setbit (x : Int) (i : U64) : Int :=
  if tstbit x i.toNat then x else x + ((2 ^ i.toNat : Nat) : Int)
/-- mpz_clrbit -/
def clrbit (x : Int) (i : U64) : Int :=
  if tstbit x i.toNat then x - ((2 ^ i.toNat : Nat) : Int) else x
/-- mpz_combit -/
def combit (x : Int) (i : U64) : Int :=
  if tstbit x i.toNat then x - ((2 ^ i.toNat : Nat) : Int) else x + ((2 ^ i.toNat : Nat) : Int)

/-! ## Memory -/

/-- The numeric address of an mpz_t and its value. mpz_set, mpz_add and mpz_sub read
    their operands before the destination changes, also when they are the same object. -/
abbrev Heap := Nat → Int

def put (h : Heap) (p : Nat) (v : Int) : Heap := fun q => if q = p then v else h q

/-- An lbits passed by value: struct { mp_bitcnt_t len; mpz_t *bits; }. -/
structure LBits where
  len : U64
  bits : Nat
deriving DecidableEq

/-- The heap and rop->len after a helper returns. rop->bits never changes. -/
structure Out where
  heap : Heap
  len : U64

/-- for (i = i0; i < bound; i++) body. The fuel is a proof device: running out gives none. -/
def up (bound : U64) (body : U64 → Heap → Heap) : Nat → U64 → Heap → Option Heap
  | 0,_,_ => none
  | k+1,i,h => if i < bound then up bound body k (i+1) (body i h) else some h

/-- for (i = i0; i >= bound; i--) body -/
def down (bound : U64) (body : U64 → Heap → Heap) : Nat → U64 → Heap → Option Heap
  | 0,_,_ => none
  | k+1,i,h => if bound ≤ i then down bound body k (i-1) (body i h) else some h

/-! ## Conversions -/

/- C sail_int_get_ui
  return mpz_get_ui(op);
-/
def sailIntGetUi (h : Heap) (op : Nat) : U64 := getUi (h op)

/- C CONVERT_OF(mach_int, sail_int)
  return mpz_get_si(op);
-/
def machOfInt (h : Heap) (op : Nat) : Option U64 := getSi (h op)

/- C CREATE_OF(mach_int, sail_int)
  return mpz_get_ui(op);
-/
def machOfIntCreate (h : Heap) (op : Nat) : U64 := getUi (h op)

/- C CONVERT_OF(sail_int, mach_int)
  mpz_set_si(*rop, op);
-/
def intOfMach (h : Heap) (r : Nat) (op : U64) : Heap := put h r (setSi op)

/- C CONVERT_OF(fbits, lbits)
  return mpz_get_ui(*op.bits);
-/
def fbitsOfLbits (h : Heap) (op : LBits) : U64 := getUi (h op.bits)

/- C CONVERT_OF(sbits, lbits)
  sbits rop;
  rop.len = op.len;
  rop.bits = mpz_get_ui(*op.bits);
  return rop;
-/
def sbitsOfLbits (h : Heap) (op : LBits) : U64 × U64 := (op.len,getUi (h op.bits))

/- C safe_rshift
  if (n >= 64) {
    return 0ul;
  } else {
    return x >> n;
  }
-/
def safeRshift (x n : U64) : U64 := if 64 ≤ n then 0 else x >>> n.toNat

/- C CONVERT_OF(lbits, fbits)
  rop->len = len;
  // use safe_rshift to correctly handle the case when we have a 0-length vector.
  mpz_set_ui(*rop->bits, op & safe_rshift(UINT64_MAX, 64 - len));
-/
def lbitsOfFbits (h : Heap) (r : Nat) (op len : U64) : Out :=
  ⟨put h r (setUi (op &&& safeRshift (BitVec.allOnes 64) (64 - len))),len⟩

/- C CONVERT_OF(lbits, sbits)
  rop->len = op.len;
  mpz_set_ui(*rop->bits, op.bits & safe_rshift(UINT64_MAX, 64 - op.len));
-/
def lbitsOfSbits (h : Heap) (r : Nat) (op : U64 × U64) : Out :=
  ⟨put h r (setUi (op.2 &&& safeRshift (BitVec.allOnes 64) (64 - op.1))),op.1⟩

/- C COPY(lbits)
  rop->len = op.len;
  mpz_set(*rop->bits, *op.bits);
-/
def copyLbits (h : Heap) (r : Nat) (op : LBits) : Out := ⟨put h r (h op.bits),op.len⟩

/- C sail_unsigned
  /* Normal form of bv_t is always positive so just return the bits. */
  mpz_set(*rop, *op.bits);
-/
def sailUnsigned (h : Heap) (r : Nat) (op : LBits) : Heap := put h r (h op.bits)

/- C sail_signed
  if (op.len == 0) {
    mpz_set_ui(*rop, 0);
  } else {
    mp_bitcnt_t sign_bit = op.len - 1;
    mpz_set(*rop, *op.bits);
    if (mpz_tstbit(*op.bits, sign_bit) != 0) {
      /* If sign bit is unset then we are done,
         otherwise clear sign_bit and subtract 2**sign_bit */
      mpz_set_ui(sail_lib_tmp1, 1);
      mpz_mul_2exp(sail_lib_tmp1, sail_lib_tmp1, sign_bit); /* 2**sign_bit */
      mpz_combit(*rop, sign_bit); /* clear sign_bit */
      mpz_sub(*rop, *rop, sail_lib_tmp1);
    }
  }
-/
def sailSigned (h : Heap) (r tmp : Nat) (op : LBits) : Heap :=
  if op.len = 0 then put h r (setUi 0)
  else
    let sign := op.len - 1
    let h := put h r (h op.bits)
    if tstbit (h op.bits) sign.toNat then
      let h := put h tmp (setUi 1)
      let h := put h tmp (mul2exp (h tmp) sign)
      let h := put h r (combit (h r) sign)
      put h r (h r - h tmp)
    else h

/- C length_lbits
  mpz_set_ui(*rop, op.len);
-/
def lengthLbits (h : Heap) (r : Nat) (op : LBits) : Heap := put h r (setUi op.len)

/-! ## Arithmetic -/

/- C normalize_lbits
  /* TODO optimisation: keep a set of masks of various sizes handy */
  mpz_set_ui(sail_lib_tmp1, 1);
  mpz_mul_2exp(sail_lib_tmp1, sail_lib_tmp1, rop->len);
  mpz_sub_ui(sail_lib_tmp1, sail_lib_tmp1, 1);
  mpz_and(*rop->bits, *rop->bits, sail_lib_tmp1);
-/
def normalize (h : Heap) (r tmp : Nat) (len : U64) : Heap :=
  let h := put h tmp (setUi 1)
  let h := put h tmp (mul2exp (h tmp) len)
  let h := put h tmp (h tmp - setUi 1)
  put h r (land (h r) (h tmp))

/- C add_bits
  rop->len = op1.len;
  mpz_add(*rop->bits, *op1.bits, *op2.bits);
  normalize_lbits(rop);
-/
def addBits (h : Heap) (r tmp : Nat) (a b : LBits) : Out :=
  ⟨normalize (put h r (h a.bits + h b.bits)) r tmp a.len,a.len⟩

/- C sub_bits
  assert(op1.len == op2.len);
  rop->len = op1.len;
  mpz_sub(*rop->bits, *op1.bits, *op2.bits);
  normalize_lbits(rop);
-/
def subBits (h : Heap) (r tmp : Nat) (a b : LBits) : Option Out :=
  if a.len = b.len then
    some ⟨normalize (put h r (h a.bits - h b.bits)) r tmp a.len,a.len⟩
  else none

/- C add_bits_int
  rop->len = op1.len;
  mpz_add(*rop->bits, *op1.bits, op2);
  normalize_lbits(rop);
-/
def addBitsInt (h : Heap) (r tmp : Nat) (a : LBits) (b : Nat) : Out :=
  ⟨normalize (put h r (h a.bits + h b)) r tmp a.len,a.len⟩

/- C sub_bits_int
  rop->len = op1.len;
  mpz_sub(*rop->bits, *op1.bits, op2);
  normalize_lbits(rop);
-/
def subBitsInt (h : Heap) (r tmp : Nat) (a : LBits) (b : Nat) : Out :=
  ⟨normalize (put h r (h a.bits - h b)) r tmp a.len,a.len⟩

/-! ## Logic -/

/- C and_bits
  assert(op1.len == op2.len);
  rop->len = op1.len;
  mpz_and(*rop->bits, *op1.bits, *op2.bits);
-/
def andBits (h : Heap) (r : Nat) (a b : LBits) : Option Out :=
  if a.len = b.len then some ⟨put h r (land (h a.bits) (h b.bits)),a.len⟩ else none

/- C or_bits
  assert(op1.len == op2.len);
  rop->len = op1.len;
  mpz_ior(*rop->bits, *op1.bits, *op2.bits);
-/
def orBits (h : Heap) (r : Nat) (a b : LBits) : Option Out :=
  if a.len = b.len then some ⟨put h r (lor (h a.bits) (h b.bits)),a.len⟩ else none

/- C xor_bits
  assert(op1.len == op2.len);
  rop->len = op1.len;
  mpz_xor(*rop->bits, *op1.bits, *op2.bits);
-/
def xorBits (h : Heap) (r : Nat) (a b : LBits) : Option Out :=
  if a.len = b.len then some ⟨put h r (lxor (h a.bits) (h b.bits)),a.len⟩ else none

/- C not_bits
  rop->len = op.len;
  mpz_set(*rop->bits, *op.bits);
  for (mp_bitcnt_t i = 0; i < op.len; i++) {
    mpz_combit(*rop->bits, i);
  }
-/
def notBits (h : Heap) (r : Nat) (op : LBits) : Option Out :=
  (up op.len (fun i h => put h r (combit (h r) i)) (op.len.toNat+1) 0
    (put h r (h op.bits))).map (⟨·,op.len⟩)

/- C eq_bits
  assert(op1.len == op2.len);
  for (mp_bitcnt_t i = 0; i < op1.len; i++) {
    if (mpz_tstbit(*op1.bits, i) != mpz_tstbit(*op2.bits, i)) return false;
  }
  return true;
-/
def eqLoop (x y : Int) (bound : U64) : Nat → U64 → Option Bool
  | 0,_ => none
  | k+1,i =>
    if i < bound then
      if tstbit x i.toNat ≠ tstbit y i.toNat then some false else eqLoop x y bound k (i+1)
    else some true
def eqBits (h : Heap) (a b : LBits) : Option Bool :=
  if a.len = b.len then eqLoop (h a.bits) (h b.bits) a.len (a.len.toNat+1) 0 else none

/-! ## Length changes -/

/- C zeros
  rop->len = mpz_get_ui(op);
  mpz_set_ui(*rop->bits, 0);
-/
def zeros (h : Heap) (r n : Nat) : Out := ⟨put h r (setUi 0),getUi (h n)⟩

/- C zero_extend
  assert(op.len <= mpz_get_ui(len));
  rop->len = mpz_get_ui(len);
  mpz_set(*rop->bits, *op.bits);
-/
def zeroExtend (h : Heap) (r : Nat) (op : LBits) (n : Nat) : Option Out :=
  if op.len ≤ getUi (h n) then some ⟨put h r (h op.bits),getUi (h n)⟩ else none

/- C sign_extend
  assert(op.len <= mpz_get_ui(len));
  rop->len = mpz_get_ui(len);
  if(mpz_tstbit(*op.bits, op.len - 1)) {
    mpz_set(*rop->bits, *op.bits);
    for(mp_bitcnt_t i = rop->len - 1; i >= op.len; i--) {
      mpz_setbit(*rop->bits, i);
    }
  } else {
    mpz_set(*rop->bits, *op.bits);
  }
-/
def signExtend (h : Heap) (r : Nat) (op : LBits) (n : Nat) : Option Out :=
  if op.len ≤ getUi (h n) then
    let len := getUi (h n)
    if tstbit (h op.bits) (op.len - 1).toNat then
      (down op.len (fun i h => put h r (setbit (h r) i)) (len.toNat - op.len.toNat + 1) (len - 1)
        (put h r (h op.bits))).map (⟨·,len⟩)
    else some ⟨put h r (h op.bits),len⟩
  else none

/- C sail_truncate
  assert(op.len >= mpz_get_ui(len));
  rop->len = mpz_get_ui(len);
  mpz_set(*rop->bits, *op.bits);
  normalize_lbits(rop);
-/
def truncate (h : Heap) (r tmp : Nat) (op : LBits) (n : Nat) : Option Out :=
  if getUi (h n) ≤ op.len then
    some ⟨normalize (put h r (h op.bits)) r tmp (getUi (h n)),getUi (h n)⟩
  else none

/- C append
  rop->len = op1.len + op2.len;
  mpz_mul_2exp(*rop->bits, *op1.bits, op2.len);
  mpz_ior(*rop->bits, *rop->bits, *op2.bits);
-/
def append (h : Heap) (r : Nat) (a b : LBits) : Out :=
  let h := put h r (mul2exp (h a.bits) b.len)
  ⟨put h r (lor (h r) (h b.bits)),a.len + b.len⟩

/- C append_64
  rop->len = rop->len + 64ul;
  mpz_mul_2exp(*rop->bits, *op.bits, 64ul);
  mpz_add_ui(*rop->bits, *rop->bits, chunk);
-/
def append64 (h : Heap) (rop op : LBits) (chunk : U64) : Out :=
  let h := put h rop.bits (mul2exp (h op.bits) 64)
  ⟨put h rop.bits (h rop.bits + setUi chunk),rop.len + 64⟩

/-! ## Bits and slices -/

/- C bitvector_access
  uint64_t n = mpz_get_ui(n_mpz);
  return (fbits) mpz_tstbit(*op.bits, n);
-/
def access (h : Heap) (op : LBits) (n : Nat) : U64 :=
  if tstbit (h op.bits) (getUi (h n)).toNat then 1 else 0

/- C update_lbits
  uint64_t n = mpz_get_ui(n_mpz);

  mpz_set(*rop->bits, *op.bits);
  rop->len = op.len;

  if (bit == UINT64_C(0)) {
    mpz_clrbit(*rop->bits, n);
  } else {
    mpz_setbit(*rop->bits, n);
  }
-/
def updateLbits (h : Heap) (r : Nat) (op : LBits) (n : Nat) (bit : U64) : Out :=
  let i := getUi (h n)
  let h := put h r (h op.bits)
  ⟨if bit = 0 then put h r (clrbit (h r) i) else put h r (setbit (h r) i),op.len⟩

/- C vector_subrange_lbits
  uint64_t n = mpz_get_ui(n_mpz);
  uint64_t m = mpz_get_ui(m_mpz);

  rop->len = n - (m - 1ul);
  mpz_fdiv_q_2exp(*rop->bits, *op.bits, m);
  normalize_lbits(rop);
-/
def subrange (h : Heap) (r tmp : Nat) (op : LBits) (nCell mCell : Nat) : Out :=
  let n := getUi (h nCell)
  let m := getUi (h mCell)
  let len := n - (m - 1)
  ⟨normalize (put h r (fdiv2exp (h op.bits) m)) r tmp len,len⟩

/- C slice
  assert(mpz_get_ui(start_mpz) + mpz_get_ui(len_mpz) <= op.len);
  uint64_t start = mpz_get_ui(start_mpz);
  uint64_t len = mpz_get_ui(len_mpz);

  mpz_set_ui(*rop->bits, 0);
  rop->len = len;

  for (uint64_t i = 0; i < len; i++) {
    if (mpz_tstbit(*op.bits, i + start)) mpz_setbit(*rop->bits, i);
  }
-/
def slice (h : Heap) (r : Nat) (op : LBits) (s n : Nat) : Option Out :=
  if getUi (h s) + getUi (h n) ≤ op.len then
    let start := getUi (h s)
    let len := getUi (h n)
    (up len (fun i h => if tstbit (h op.bits) (i+start).toNat then put h r (setbit (h r) i) else h)
      (len.toNat+1) 0 (put h r (setUi 0))).map (⟨·,len⟩)
  else none

/-- The body shared by the two slice updates: copy bit i of the slice to bit i + start. -/
def move (r src : Nat) (start i : U64) (h : Heap) : Heap :=
  if tstbit (h src) i.toNat then put h r (setbit (h r) (i+start)) else put h r (clrbit (h r) (i+start))

/- C set_slice
  uint64_t start = mpz_get_ui(start_mpz);

  mpz_set(*rop->bits, *op.bits);
  rop->len = op.len;

  for (uint64_t i = 0; i < slice.len; i++) {
    if (mpz_tstbit(*slice.bits, i)) {
      mpz_setbit(*rop->bits, i + start);
    } else {
      mpz_clrbit(*rop->bits, i + start);
    }
  }
-/
def setSlice (h : Heap) (r : Nat) (op : LBits) (s : Nat) (part : LBits) : Option Out :=
  let start := getUi (h s)
  (up part.len (move r part.bits start) (part.len.toNat+1) 0 (put h r (h op.bits))).map (⟨·,op.len⟩)

/- C vector_update_subrange_lbits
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
-/
def updateSubrange (h : Heap) (r : Nat) (op : LBits) (nCell mCell : Nat) (part : LBits) : Option Out :=
  let n := getUi (h nCell)
  let m := getUi (h mCell)
  (up (n - (m - 1)) (move r part.bits m) ((n - (m - 1)).toNat+1) 0
    (put h r (h op.bits))).map (⟨·,op.len⟩)

/-! ## Shifts -/

/- C shiftl
  rop->len = op1.len;
  mpz_mul_2exp(*rop->bits, *op1.bits, mpz_get_ui(op2));
  normalize_lbits(rop);
-/
def shiftl (h : Heap) (r tmp : Nat) (op : LBits) (n : Nat) : Out :=
  ⟨normalize (put h r (mul2exp (h op.bits) (getUi (h n)))) r tmp op.len,op.len⟩

/- C shiftr
  rop->len = op1.len;
  mpz_tdiv_q_2exp(*rop->bits, *op1.bits, mpz_get_ui(op2));
-/
def shiftr (h : Heap) (r : Nat) (op : LBits) (n : Nat) : Out :=
  ⟨put h r (tdiv2exp (h op.bits) (getUi (h n))),op.len⟩

/-! ## The bit operations meet their description

    These do not justify the contracts. They check that the definitions above say what the
    manual says about each bit of an infinite two's complement number. -/

theorem disjoint (a b : Nat) (h : a &&& b = 0) : a + b = a ||| b := by
  have la : a < 2^(a+b) := Nat.lt_of_le_of_lt (Nat.le_add_right a b) Nat.lt_two_pow_self
  have lb : b < 2^(a+b) := Nat.lt_of_le_of_lt (Nat.le_add_left b a) Nat.lt_two_pow_self
  have key := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero
    (BitVec.ofNat (a+b) a) (BitVec.ofNat (a+b) b) (by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt la,Nat.mod_eq_of_lt lb,h]))
  simpa [Nat.mod_eq_of_lt la,Nat.mod_eq_of_lt lb,Nat.mod_eq_of_lt Nat.lt_two_pow_self] using key

theorem without (m n i : Nat) : (m - (m &&& n)).testBit i = (m.testBit i && !n.testBit i) := by
  have split : (m ^^^ (m &&& n)) + (m &&& n) = m := by
    rw [disjoint]
    · apply Nat.eq_of_testBit_eq
      intro j
      simp
      cases m.testBit j <;> cases n.testBit j <;> rfl
    · apply Nat.eq_of_testBit_eq
      intro j
      simp
      cases m.testBit j <;> cases n.testBit j <;> simp
  have eq : m - (m &&& n) = m ^^^ (m &&& n) := by omega
  rw [eq]
  simp
  cases m.testBit i <;> cases n.testBit i <;> rfl

theorem tstbit_land (x y : Int) (i : Nat) : tstbit (land x y) i = (tstbit x i && tstbit y i) := by
  cases x <;> cases y <;> simp [land,tstbit,without,Bool.and_comm]

theorem tstbit_lor (x y : Int) (i : Nat) : tstbit (lor x y) i = (tstbit x i || tstbit y i) := by
  cases x <;> cases y <;> simp [lor,tstbit,without,Bool.or_comm]

theorem tstbit_lxor (x y : Int) (i : Nat) : tstbit (lxor x y) i = (tstbit x i ^^ tstbit y i) := by
  cases x <;> cases y <;> simp [lxor,tstbit]

/-- The lowest n bits, for negative numbers too. -/
theorem land_mask (x : Int) (n : Nat) : land x (((2^n : Nat) : Int) - 1) = x % ((2^n : Nat) : Int) := by
  have pos : 0 < 2^n := Nat.two_pow_pos n
  have cast : ((2^n : Nat) : Int) - 1 = Int.ofNat (2^n-1) := by
    simp only [Int.ofNat_eq_natCast]
    omega
  rw [cast]
  cases x with
  | ofNat m => simp only [land,Nat.and_two_pow_sub_one_eq_mod,Int.ofNat_eq_natCast]; norm_cast
  | negSucc m =>
    simp only [land]
    rw [Int.negSucc_emod m (by exact_mod_cast pos),Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt m pos
    simp only [Int.ofNat_eq_natCast]
    norm_cast
    omega

#print axioms disjoint
#print axioms without
#print axioms tstbit_land
#print axioms tstbit_lor
#print axioms tstbit_lxor
#print axioms land_mask
end NiuePay.RuntimeMixed
