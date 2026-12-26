import Std

/-! Fixed-width helpers of the Sail 0.19 C runtime (`lib/sail.c`, LP64) that the generated
    Arm model calls. A definition returning `Option` models one C function: `none` is C11
    undefined behaviour, so `some` states that every shift in the body is defined.
    The C text above each definition is compared with the pinned source by `runtime_repair.py`.
    Reading that text as the Lean term below it is a trusted step. -/
namespace NiuePay.RuntimeRepairFixed
set_option autoImplicit false

abbrev Word := BitVec 64
def ones : Word := BitVec.allOnes 64

/-- C11 6.5.7 on `uint64_t`: a count of 64 or more is undefined. -/
def shl (x n : Word) : Option Word := if n.toNat < 64 then some (x <<< n.toNat) else none
def shr (x n : Word) : Option Word := if n.toNat < 64 then some (x >>> n.toNat) else none

structure SBits where
  len : Word
  bits : Word
deriving DecidableEq

/-- A `sbits` value holding exactly the `w`-bit vector `v`, with zero unused bits. -/
structure Rep (s : SBits) {w : Nat} (v : BitVec w) : Prop where
  fits : w ≤ 64
  len : s.len = BitVec.ofNat 64 w
  bits : s.bits = v.setWidth 64

/-! ## Transcriptions -/

/- C bzhi_u64
  return bits & (UINT64_MAX >> (64 - len));
-/
def bzhi (bits len : Word) : Option Word := do
  let m ← shr ones (64#64 - len)
  return bits &&& m

/- C eq_bit
  return a == b;
-/
def eqBit (a b : Word) : Bool := a == b

/- C safe_rshift
  if (n >= 64) {
    return 0ul;
  } else {
    return x >> n;
  }
-/
def safeRshift (x n : Word) : Option Word := if 64#64 ≤ n then some 0#64 else shr x n

/- C CONVERT_OF(fbits, sbits)
  return op.bits;
-/
def fbitsOfSbits (op : SBits) : Word := op.bits

/- C CONVERT_OF(sbits, fbits)
  sbits rop;
  rop.len = len;
  rop.bits = op;
  return rop;
-/
def sbitsOfFbits (op len : Word) : SBits := ⟨len, op⟩

/- C undefined_sbits
  sbits rop;
  rop.bits = UINT64_C(0);
  rop.len = UINT64_C(0);
  return rop;
-/
def undefinedSbits : SBits := ⟨0#64, 0#64⟩

/- C append_sf
  sbits rop;
  rop.bits = (op1.bits << len) | op2;
  rop.len = op1.len + len;
  return rop;
-/
def appendSF (op1 : SBits) (op2 len : Word) : Option SBits := do
  let high ← shl op1.bits len
  return ⟨op1.len + len, high ||| op2⟩

/- C append_fs
  sbits rop;
  rop.bits = (op1 << op2.len) | op2.bits;
  rop.len = len + op2.len;
  return rop;
-/
def appendFS (op1 len : Word) (op2 : SBits) : Option SBits := do
  let high ← shl op1 op2.len
  return ⟨len + op2.len, high ||| op2.bits⟩

/- C append_ss
  sbits rop;
  rop.bits = (op1.bits << op2.len) | op2.bits;
  rop.len = op1.len + op2.len;
  return rop;
-/
def appendSS (op1 op2 : SBits) : Option SBits := do
  let high ← shl op1.bits op2.len
  return ⟨op1.len + op2.len, high ||| op2.bits⟩

/- C eq_sbits
  return op1.bits == op2.bits;
-/
def eqSbits (op1 op2 : SBits) : Bool := op1.bits == op2.bits

/- C neq_sbits
  return op1.bits != op2.bits;
-/
def neqSbits (op1 op2 : SBits) : Bool := op1.bits != op2.bits

/- C not_sbits
  sbits rop;
  rop.bits = (~op.bits) & bzhi_u64(UINT64_MAX, op.len);
  rop.len = op.len;
  return rop;
-/
def notSbits (op : SBits) : Option SBits := do
  let m ← bzhi ones op.len
  return ⟨op.len, ~~~op.bits &&& m⟩

/- C xor_sbits
  sbits rop;
  rop.bits = op1.bits ^ op2.bits;
  rop.len = op1.len;
  return rop;
-/
def xorSbits (op1 op2 : SBits) : SBits := ⟨op1.len, op1.bits ^^^ op2.bits⟩

/- C or_sbits
  sbits rop;
  rop.bits = op1.bits | op2.bits;
  rop.len = op1.len;
  return rop;
-/
def orSbits (op1 op2 : SBits) : SBits := ⟨op1.len, op1.bits ||| op2.bits⟩

/- C and_sbits
  sbits rop;
  rop.bits = op1.bits & op2.bits;
  rop.len = op1.len;
  return rop;
-/
def andSbits (op1 op2 : SBits) : SBits := ⟨op1.len, op1.bits &&& op2.bits⟩

/- C add_sbits
  sbits rop;
  rop.bits = (op1.bits + op2.bits) & bzhi_u64(UINT64_MAX, op1.len);
  rop.len = op1.len;
  return rop;
-/
def addSbits (op1 op2 : SBits) : Option SBits := do
  let m ← bzhi ones op1.len
  return ⟨op1.len, (op1.bits + op2.bits) &&& m⟩

/- C sub_sbits
  sbits rop;
  rop.bits = (op1.bits - op2.bits) & bzhi_u64(UINT64_MAX, op1.len);
  rop.len = op1.len;
  return rop;
-/
def subSbits (op1 op2 : SBits) : Option SBits := do
  let m ← bzhi ones op1.len
  return ⟨op1.len, (op1.bits - op2.bits) &&& m⟩

/- C shl_mach_int
  return op1 << op2;
-/
/-- `int64_t`: the count must be in range, the operand nonnegative and the product representable. -/
def shlMach (op1 op2 : Word) : Option Word :=
  if 0 ≤ op2.toInt ∧ op2.toInt < 64 ∧ 0 ≤ op1.toInt ∧ op1.toInt * 2^op2.toNat < 2^63
  then some (op1 <<< op2.toNat) else none

/- C shr_mach_int
  return op1 >> op2;
-/
/-- `int64_t`: a negative operand is implementation defined. Clang documents an arithmetic shift. -/
def shrMach (op1 op2 : Word) : Option Word :=
  if 0 ≤ op2.toInt ∧ op2.toInt < 64 then some (op1.sshiftRight op2.toNat) else none

/- C update_fbits
     const fbits mask = UINT64_C(1) << n;
     return (bit & 1) == 1 ? op | mask : op & ~mask;
-/
def updateFbits (op n bit : Word) : Option Word := do
  let mask ← shl 1#64 n
  return if bit &&& 1#64 == 1#64 then op ||| mask else op &&& ~~~mask

/- C original update_fbits
     if ((bit & 1) == 1) {
          return op | (bit << n);
     } else {
          return op & ~(bit << n);
     }
-/
def originalUpdate (op n bit : Word) : Option Word :=
  if bit &&& 1#64 == 1#64 then do let s ← shl bit n; return op ||| s
  else do let s ← shl bit n; return op &&& ~~~s

/- C CONVERT_OF(lbits, fbits)
  rop->len = len;
  // use safe_rshift to correctly handle the case when we have a 0-length vector.
  mpz_set_ui(*rop->bits, op & safe_rshift(UINT64_MAX, 64 - len));
-/
/- C CONVERT_OF(lbits, sbits)
  rop->len = op.len;
  mpz_set_ui(*rop->bits, op.bits & safe_rshift(UINT64_MAX, 64 - op.len));
-/
/-- The machine word given to GMP by both conversions. GMP itself is outside this module. -/
def longWord (op len : Word) : Option Word := do
  let m ← safeRshift ones (64#64 - len)
  return op &&& m

/-! ## Counts and masks -/

theorem countNat {w : Nat} (h : w ≤ 64) : (BitVec.ofNat 64 w).toNat = w := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem restNat {w : Nat} (h : w ≤ 64) : (64#64 - BitVec.ofNat 64 w).toNat = 64 - w := by
  rw [BitVec.toNat_sub, countNat h]; simp only [BitVec.toNat_ofNat]; omega

/-- `64 - len` wraps modulo 2^64, so it is a legal count exactly for 1 ≤ len ≤ 64. -/
theorem restValid (len : Word) :
    (64#64 - len).toNat < 64 ↔ 1 ≤ len.toNat ∧ len.toNat ≤ 64 := by
  have := len.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem maskBit {w : Nat} (h : w ≤ 64) (i : Nat) :
    (ones >>> (64 - w)).getLsbD i = decide (i < w) := by
  rw [ones, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]; omega

theorem masked {w : Nat} (h : w ≤ 64) (x : Word) :
    x &&& ones >>> (64 - w) = (x.setWidth w).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, maskBit h, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp [hi, Bool.and_comm]

theorem maskWidth {w : Nat} (h : w ≤ 64) (x : Word) :
    (x &&& ones >>> (64 - w)).toNat = x.toNat % 2^w := by
  rw [masked h, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.pow_le_pow_right (by omega) h)

/-! ## Single words -/

theorem safeRshiftTotal (x n : Word) : safeRshift x n = some (x >>> n.toNat) := by
  have le : 64#64 ≤ n ↔ 64 ≤ n.toNat := by rw [BitVec.le_def]; rfl
  rw [safeRshift, shr]
  by_cases h : n.toNat < 64
  · rw [if_neg (fun g => absurd (le.mp g) (by omega)), if_pos h]
  · rw [if_pos (le.mpr (by omega))]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
    · rfl
    · exact Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))

theorem safeRshiftNat (x n : Word) :
    (safeRshift x n).map BitVec.toNat = some (x.toNat / 2^n.toNat) := by
  rw [safeRshiftTotal, Option.map_some, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bzhiDefined (x len : Word) :
    (bzhi x len).isSome ↔ 1 ≤ len.toNat ∧ len.toNat ≤ 64 := by
  rw [← restValid, bzhi, shr]
  generalize (64#64 - len).toNat = n
  by_cases h : n < 64 <;> simp [h]

theorem bzhiCorrect {w : Nat} (pos : 1 ≤ w) (h : w ≤ 64) (x : Word) :
    bzhi x (BitVec.ofNat 64 w) = some ((x.setWidth w).setWidth 64) := by
  rw [bzhi, shr, restNat h, if_pos (by omega), ← masked h]; rfl

theorem eqBitCorrect (a b : BitVec 1) :
    eqBit (a.setWidth 64) (b.setWidth 64) = decide (a = b) := by
  revert a b; decide

theorem longWordCorrect {w : Nat} (h : w ≤ 64) (x : Word) :
    longWord x (BitVec.ofNat 64 w) = some ((x.setWidth w).setWidth 64) := by
  rw [longWord, safeRshiftTotal, restNat h, ← masked h]; rfl

theorem updateDefined (op n bit : Word) : (updateFbits op n bit).isSome ↔ n.toNat < 64 := by
  rw [updateFbits, shl]; by_cases h : n.toNat < 64 <;> simp [h]

theorem oneHot (n i : Nat) (h : i < 64) : (1#64 <<< n).getLsbD i = decide (i = n) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Bool.eq_iff_iff]
  simp [h]; omega

theorem lowBit (b : Word) : (b &&& 1#64 == 1#64) = b.getLsbD 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  constructor
  · intro eq
    have h := congrArg (fun x : Word => x.getLsbD 0) eq
    simpa [BitVec.getLsbD_one] using h
  · intro set
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    by_cases hi : i = 0 <;> simp [hi, BitVec.getLsbD_one, set]

theorem updateCorrect (op n bit : Word) (valid : n.toNat < 64) :
    ∃ r, updateFbits op n bit = some r ∧
      ∀ i, i < 64 → r.getLsbD i = if i = n.toNat then bit.getLsbD 0 else op.getLsbD i := by
  refine ⟨_, by rw [updateFbits, shl, if_pos valid]; rfl, ?_⟩
  intro i h
  rw [lowBit]
  cases bit.getLsbD 0 <;>
    simp only [↓reduceIte, Bool.false_eq_true, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_not, oneHot _ i h] <;>
    by_cases e : i = n.toNat <;> simp [e, h, valid]

/-- The original body leaves a set bit in place when asked to clear it. -/
theorem originalWrong :
    originalUpdate 1#64 0#64 0#64 = some 1#64 ∧ updateFbits 1#64 0#64 0#64 = some 0#64 := by decide

/-- Every generated call passes a zero word, index 0 and a normalised bit. -/
theorem updateSites (b : BitVec 1) :
    originalUpdate 0#64 0#64 (b.setWidth 64) = some (b.setWidth 64) ∧
    updateFbits 0#64 0#64 (b.setWidth 64) = some (b.setWidth 64) := by revert b; decide

/-! ## Machine integers -/

theorem count {n : Word} (low : 0 ≤ n.toInt) (high : n.toInt < 64) :
    n.toNat < 64 ∧ n.toInt = n.toNat := by
  have := n.isLt
  rw [BitVec.toInt_eq_toNat_cond] at *
  split at low <;> simp_all <;> omega

theorem shlMachCorrect (x n : Word) (low : 0 ≤ n.toInt) (high : n.toInt < 64)
    (nonneg : 0 ≤ x.toInt) (fits : x.toInt * 2^n.toNat < 2^63) :
    ∃ r, shlMach x n = some r ∧ r.toInt = x.toInt * 2^n.toNat := by
  refine ⟨_, if_pos ⟨low, high, nonneg, fits⟩, ?_⟩
  have same : x.toInt = x.toNat := by
    have := x.isLt
    rw [BitVec.toInt_eq_toNat_cond] at *
    split at nonneg <;> simp_all <;> omega
  rw [same] at fits ⊢
  have bound : x.toNat * 2^n.toNat < 2^63 := by
    have h : ((x.toNat * 2^n.toNat : Nat) : Int) < ((2^63 : Nat) : Int) := by
      simpa only [Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] using fits
    exact Int.ofNat_lt.mp h
  have value : (x <<< n.toNat).toNat = x.toNat * 2^n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [value]; omega), value]
  simp

theorem shrMachCorrect (x n : Word) (low : 0 ≤ n.toInt) (high : n.toInt < 64) :
    ∃ r, shrMach x n = some r ∧ r.toInt = x.toInt / 2^n.toNat := by
  refine ⟨_, if_pos ⟨low, high⟩, ?_⟩
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp

/-! ## Small vectors -/

theorem canonical (s : SBits) {w : Nat} (h : w ≤ 64) (len : s.len = BitVec.ofNat 64 w)
    (small : s.bits.toNat < 2^w) : Rep s (s.bits.setWidth w) := by
  refine ⟨h, len, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt s.bits.isLt]

/-- Every vector of at most 64 bits has a representation, so the theorems below apply. -/
theorem represented {w : Nat} (h : w ≤ 64) (v : BitVec w) :
    Rep ⟨BitVec.ofNat 64 w, v.setWidth 64⟩ v := ⟨h, rfl, rfl⟩

theorem repNat {s : SBits} {w : Nat} {v : BitVec w} (h : Rep s v) : s.bits.toNat = v.toNat := by
  rw [h.bits, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) h.fits)

theorem repLen {s : SBits} {w : Nat} {v : BitVec w} (h : Rep s v) : s.len.toNat = w := by
  rw [h.len, countNat h.fits]

theorem fbitsCorrect {s : SBits} {w : Nat} {v : BitVec w} (h : Rep s v) :
    fbitsOfSbits s = v.setWidth 64 := h.bits

/-- The conversion does not mask: it is canonical exactly when the word already fits. -/
theorem sbitsCorrect {w : Nat} (h : w ≤ 64) (x : Word) :
    Rep (sbitsOfFbits x (BitVec.ofNat 64 w)) (x.setWidth w) ↔ x.toNat < 2^w := by
  constructor
  · intro r
    have := repNat r
    rw [sbitsOfFbits] at this
    simp only at this
    rw [this]; exact BitVec.isLt _
  · exact fun small => canonical ⟨BitVec.ofNat 64 w, x⟩ h rfl small

theorem undefinedWidth {w : Nat} (v : BitVec w) : Rep undefinedSbits v → w = 0 := by
  intro h; simpa [undefinedSbits] using (repLen h).symm

theorem joinedBit {u v i : Nat} (a : BitVec u) (b : BitVec v) (hi : i < 64) :
    (a.setWidth 64 <<< v ||| b.setWidth 64).getLsbD i = (a ++ b).getLsbD i := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases h : i < v
  · simp [h, hi]
  · have : b.getLsbD i = false := BitVec.getLsbD_of_ge b i (by omega)
    simp [h, hi, this]; omega

theorem joined {u v : Nat} (a : BitVec u) (b : BitVec v) (h : u + v ≤ 64) :
    Rep ⟨BitVec.ofNat 64 u + BitVec.ofNat 64 v, a.setWidth 64 <<< v ||| b.setWidth 64⟩
      (a ++ b) := by
  refine ⟨h, ?_, ?_⟩
  · rw [BitVec.ofNat_add]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [joinedBit a b hi, BitVec.getLsbD_setWidth]; simp [hi]

theorem appendDefined (op1 op2 : SBits) : (appendSS op1 op2).isSome ↔ op2.len.toNat < 64 := by
  rw [appendSS, shl]; by_cases h : op2.len.toNat < 64 <;> simp [h]

theorem appendSSCorrect {u v : Nat} {s t : SBits} {a : BitVec u} {b : BitVec v}
    (hs : Rep s a) (ht : Rep t b) (short : v < 64) (total : u + v ≤ 64) :
    ∃ r, appendSS s t = some r ∧ Rep r (a ++ b) := by
  refine ⟨_, by rw [appendSS, shl, if_pos (by rw [repLen ht]; exact short)]; rfl, ?_⟩
  rw [repLen ht, hs.len, ht.len, hs.bits, ht.bits]
  exact joined a b total

theorem appendFSCorrect {u v : Nat} {t : SBits} (a : BitVec u) {b : BitVec v}
    (ht : Rep t b) (short : v < 64) (total : u + v ≤ 64) :
    ∃ r, appendFS (a.setWidth 64) (BitVec.ofNat 64 u) t = some r ∧ Rep r (a ++ b) := by
  refine ⟨_, by rw [appendFS, shl, if_pos (by rw [repLen ht]; exact short)]; rfl, ?_⟩
  rw [repLen ht, ht.len, ht.bits]
  exact joined a b total

theorem appendSFCorrect {u v : Nat} {s : SBits} {a : BitVec u} (b : BitVec v)
    (hs : Rep s a) (short : v < 64) (total : u + v ≤ 64) :
    ∃ r, appendSF s (b.setWidth 64) (BitVec.ofNat 64 v) = some r ∧ Rep r (a ++ b) := by
  refine ⟨_, by rw [appendSF, shl, if_pos (by rw [countNat (by omega)]; exact short)]; rfl, ?_⟩
  rw [countNat (by omega), hs.len, hs.bits]
  exact joined a b total

theorem widen {w : Nat} (h : w ≤ 64) (a b : BitVec w) :
    a.setWidth 64 = b.setWidth 64 ↔ a = b := by
  constructor
  · intro eq
    have := congrArg (BitVec.setWidth w) eq
    simpa [BitVec.setWidth_setWidth_of_le _ h] using this
  · rintro rfl; rfl

theorem eqCorrect {w : Nat} {s t : SBits} {a b : BitVec w} (hs : Rep s a) (ht : Rep t b) :
    eqSbits s t = decide (a = b) ∧ neqSbits s t = decide (a ≠ b) := by
  rw [eqSbits, neqSbits, hs.bits, ht.bits]
  constructor
  · rw [Bool.eq_iff_iff]; simp [widen hs.fits]
  · rw [Bool.eq_iff_iff]; simp [widen hs.fits]

theorem bitwiseCorrect {w : Nat} {s t : SBits} {a b : BitVec w} (hs : Rep s a) (ht : Rep t b) :
    Rep (xorSbits s t) (a ^^^ b) ∧ Rep (orSbits s t) (a ||| b) ∧ Rep (andSbits s t) (a &&& b) := by
  refine ⟨⟨hs.fits, hs.len, ?_⟩, ⟨hs.fits, hs.len, ?_⟩, ⟨hs.fits, hs.len, ?_⟩⟩
  · simp only [xorSbits, hs.bits, ht.bits, BitVec.setWidth_xor]
  · simp only [orSbits, hs.bits, ht.bits, BitVec.setWidth_or]
  · simp only [andSbits, hs.bits, ht.bits, BitVec.setWidth_and]

theorem fullMask {w : Nat} (pos : 1 ≤ w) (h : w ≤ 64) :
    bzhi ones (BitVec.ofNat 64 w) = some (ones >>> (64 - w)) := by
  rw [bzhi, shr, restNat h, if_pos (by omega)]
  exact congrArg some BitVec.allOnes_and

theorem notDefined (s : SBits) : (notSbits s).isSome ↔ 1 ≤ s.len.toNat ∧ s.len.toNat ≤ 64 := by
  rw [← bzhiDefined ones, notSbits]; cases bzhi ones s.len <;> simp

theorem addDefined (s t : SBits) :
    ((addSbits s t).isSome ↔ 1 ≤ s.len.toNat ∧ s.len.toNat ≤ 64) ∧
    ((subSbits s t).isSome ↔ 1 ≤ s.len.toNat ∧ s.len.toNat ≤ 64) := by
  rw [← bzhiDefined ones, addSbits, subSbits]; cases bzhi ones s.len <;> simp

theorem notCorrect {w : Nat} {s : SBits} {a : BitVec w} (hs : Rep s a) (pos : 1 ≤ w) :
    ∃ r, notSbits s = some r ∧ Rep r (~~~a) := by
  refine ⟨_, by rw [notSbits, hs.len, fullMask pos hs.fits]; rfl, hs.fits, rfl, ?_⟩
  simp only [masked hs.fits, hs.bits]
  congr 1
  rw [BitVec.setWidth_not hs.fits, BitVec.setWidth_setWidth_of_le _ hs.fits, BitVec.setWidth_eq]

theorem addCorrect {w : Nat} {s t : SBits} {a b : BitVec w} (hs : Rep s a) (ht : Rep t b)
    (pos : 1 ≤ w) : ∃ r, addSbits s t = some r ∧ Rep r (a + b) := by
  refine ⟨_, by rw [addSbits, hs.len, fullMask pos hs.fits]; rfl, hs.fits, rfl, ?_⟩
  simp only [masked hs.fits, hs.bits, ht.bits]
  congr 1
  rw [BitVec.setWidth_add _ _ hs.fits, BitVec.setWidth_setWidth_of_le _ hs.fits,
    BitVec.setWidth_setWidth_of_le _ hs.fits, BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem subCorrect {w : Nat} {s t : SBits} {a b : BitVec w} (hs : Rep s a) (ht : Rep t b)
    (pos : 1 ≤ w) : ∃ r, subSbits s t = some r ∧ Rep r (a - b) := by
  refine ⟨_, by rw [subSbits, hs.len, fullMask pos hs.fits]; rfl, hs.fits, rfl, ?_⟩
  simp only [masked hs.fits, hs.bits, ht.bits]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have ha := repNat hs
  have hb := repNat ht
  rw [hs.bits] at ha
  rw [ht.bits] at hb
  have p : 2^w ∣ 2^64 := Nat.pow_dvd_pow 2 hs.fits
  have lb := b.isLt
  have le : 2^w ≤ 2^64 := Nat.pow_le_pow_right (by omega) hs.fits
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_sub, ha, hb, Nat.mod_mod_of_dvd _ p]
  obtain ⟨k, hk⟩ := p
  have : 2^64 - b.toNat + a.toNat = (2^w - b.toNat + a.toNat) + 2^w * (k - 1) := by
    have : k ≠ 0 := by rintro rfl; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero this
    rw [hk, Nat.succ_sub_one, Nat.mul_succ]; omega
  rw [this, Nat.add_mul_mod_self_left]

#print axioms countNat
#print axioms restNat
#print axioms restValid
#print axioms maskBit
#print axioms masked
#print axioms maskWidth
#print axioms safeRshiftTotal
#print axioms safeRshiftNat
#print axioms bzhiDefined
#print axioms bzhiCorrect
#print axioms eqBitCorrect
#print axioms longWordCorrect
#print axioms updateDefined
#print axioms oneHot
#print axioms lowBit
#print axioms updateCorrect
#print axioms originalWrong
#print axioms updateSites
#print axioms count
#print axioms shlMachCorrect
#print axioms shrMachCorrect
#print axioms canonical
#print axioms represented
#print axioms repNat
#print axioms repLen
#print axioms fbitsCorrect
#print axioms sbitsCorrect
#print axioms undefinedWidth
#print axioms joinedBit
#print axioms joined
#print axioms appendDefined
#print axioms appendSSCorrect
#print axioms appendFSCorrect
#print axioms appendSFCorrect
#print axioms widen
#print axioms eqCorrect
#print axioms bitwiseCorrect
#print axioms fullMask
#print axioms notDefined
#print axioms addDefined
#print axioms notCorrect
#print axioms addCorrect
#print axioms subCorrect
end NiuePay.RuntimeRepairFixed
