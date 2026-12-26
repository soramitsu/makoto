import RuntimeRepairFixed

/-! Operands outside the preconditions of `RuntimeRepairFixed`, and the separately proposed
    replacements. The candidate runtime does not contain these replacements.
    `lslv` and `lsrv` are the AArch64 register shifts that clang emits for the C shifts at `-O0`:
    they reduce the count modulo 64. That model explains the observed target behaviour of an
    undefined C expression. It gives the C source no meaning. -/
namespace NiuePay.RuntimeRepairDefects
open NiuePay.RuntimeRepairFixed
set_option autoImplicit false

def lslv (x n : Word) : Word := x <<< (n.toNat % 64)
def lsrv (x n : Word) : Word := x >>> (n.toNat % 64)

def bzhiTarget (x len : Word) : Word := x &&& lsrv ones (64#64 - len)
def notTarget (s : SBits) : SBits := ⟨s.len, ~~~s.bits &&& bzhiTarget ones s.len⟩
def addTarget (s t : SBits) : SBits := ⟨s.len, (s.bits + t.bits) &&& bzhiTarget ones s.len⟩
def subTarget (s t : SBits) : SBits := ⟨s.len, (s.bits - t.bits) &&& bzhiTarget ones s.len⟩
def appendTarget (s t : SBits) : SBits := ⟨s.len + t.len, lslv s.bits t.len ||| t.bits⟩

/-! ## Width zero -/

theorem zeroUndefined (x : Word) (s t : SBits) (h : s.len = 0#64) :
    bzhi x 0#64 = none ∧ notSbits s = none ∧ addSbits s t = none ∧ subSbits s t = none := by
  have z : ∀ y : Word, bzhi y 0#64 = none := by
    intro y; rw [bzhi, shr, if_neg (by decide)]; rfl
  refine ⟨z x, ?_, ?_, ?_⟩
  · rw [notSbits, h, z]; rfl
  · rw [addSbits, h, z]; rfl
  · rw [subSbits, h, z]; rfl

theorem targetAgrees (x len : Word) (low : 1 ≤ len.toNat) (high : len.toNat ≤ 64) :
    bzhi x len = some (bzhiTarget x len) := by
  have h := (restValid len).mpr ⟨low, high⟩
  rw [bzhi, shr, if_pos h, bzhiTarget, lsrv, Nat.mod_eq_of_lt h]; rfl

theorem zeroTarget (x : Word) : bzhiTarget x 0#64 = x := by
  rw [bzhiTarget, lsrv, show (64#64 - 0#64).toNat % 64 = 0 from rfl]
  exact BitVec.and_allOnes

/-- Minimal counterexample: complementing the empty vector sets all 64 unused bits. -/
theorem emptyNot : notTarget undefinedSbits = ⟨0#64, ones⟩ := by decide

theorem emptyNotWrong (v : BitVec 0) :
    Rep undefinedSbits v ∧ ¬ Rep (notTarget undefinedSbits) (~~~v) := by
  constructor
  · exact ⟨by omega, rfl, by rw [BitVec.eq_nil v]; rfl⟩
  · intro h
    have bits := h.bits
    rw [emptyNot, BitVec.eq_nil (~~~v)] at bits
    exact absurd bits (by decide)

/-- Addition and subtraction reach the same undefined shift, with the right target value. -/
theorem emptyArithmetic :
    addTarget undefinedSbits undefinedSbits = undefinedSbits ∧
    subTarget undefinedSbits undefinedSbits = undefinedSbits := by decide

/-! ## A 64-bit second operand -/

theorem wideUndefined (s t : SBits) (x : Word) (h : t.len = 64#64) :
    appendSS s t = none ∧ appendFS x s.len t = none ∧ appendSF s x 64#64 = none := by
  refine ⟨?_, ?_, ?_⟩
  · rw [appendSS, shl, h, if_neg (by decide)]; rfl
  · rw [appendFS, shl, h, if_neg (by decide)]; rfl
  · rw [appendSF, shl, if_neg (by decide)]; rfl

/-- A 64-bit second operand only fits after an empty first one. The target value is then right. -/
theorem wideTarget (t : BitVec 64) :
    appendTarget undefinedSbits ⟨64#64, t⟩ = ⟨64#64, t⟩ := by
  rw [appendTarget, undefinedSbits, lslv]; simp

/-- Two operands totalling more than 64 bits have no small representation. -/
theorem overflow {u v : Nat} (s : SBits) (a : BitVec u) (b : BitVec v) (h : 64 < u + v) :
    ¬ Rep s (a ++ b) := fun r => absurd r.fits (by omega)

/-! ## Other preconditions -/

theorem undefinedPositive {w : Nat} (h : 0 < w) (v : BitVec w) : ¬ Rep undefinedSbits v :=
  fun r => absurd (undefinedWidth v r) (by omega)

/-- Beyond 64 bits the subtraction wraps and the mask discards the whole word. -/
theorem longTooWide (x len : Word) (h : 64 < len.toNat) : longWord x len = some 0#64 := by
  have large : 64 ≤ (64#64 - len).toNat := by
    have := mt (restValid len).mp (by omega); omega
  rw [longWord, safeRshiftTotal]
  have : ones >>> (64#64 - len).toNat = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
    · rfl
    · exact Nat.lt_of_lt_of_le ones.isLt (Nat.pow_le_pow_right (by omega) large)
  rw [this]; exact congrArg some BitVec.and_zero

/-- Equality reads neither the lengths nor a normalised part of a noncanonical word. -/
theorem equalityLimits :
    eqSbits ⟨1#64, 1#64⟩ ⟨2#64, 1#64⟩ = true ∧ eqSbits ⟨1#64, 3#64⟩ ⟨1#64, 1#64⟩ = false := by
  decide

theorem machineLimits :
    shlMach 1#64 63#64 = none ∧ shlMach 1#64 62#64 = some (1#64 <<< 62) ∧
    shlMach (-1#64) 1#64 = none ∧ shlMach 1#64 (-1#64) = none ∧ shrMach 1#64 64#64 = none := by
  decide

/-! ## Proposed replacements -/

/- P bzhi_u64
  return bits & safe_rshift(UINT64_MAX, 64 - len);
-/
def bzhiProposed (x len : Word) : Option Word := longWord x len

/- P append_shift
  return n >= 64 ? 0 : x << n;
-/
def appendShift (x n : Word) : Option Word := if 64#64 ≤ n then some 0#64 else shl x n

def notProposed (s : SBits) : Option SBits := do
  let m ← bzhiProposed ones s.len
  return ⟨s.len, ~~~s.bits &&& m⟩
def addProposed (s t : SBits) : Option SBits := do
  let m ← bzhiProposed ones s.len
  return ⟨s.len, (s.bits + t.bits) &&& m⟩
def subProposed (s t : SBits) : Option SBits := do
  let m ← bzhiProposed ones s.len
  return ⟨s.len, (s.bits - t.bits) &&& m⟩
def appendProposed (s t : SBits) : Option SBits := do
  let high ← appendShift s.bits t.len
  return ⟨s.len + t.len, high ||| t.bits⟩

theorem bzhiCompatible (x len y : Word) (h : bzhi x len = some y) :
    bzhiProposed x len = some y := by
  have range := (bzhiDefined x len).mp (by rw [h]; rfl)
  have same : len = BitVec.ofNat 64 len.toNat := by simp
  rw [same, bzhiCorrect range.1 range.2] at h
  rw [same, bzhiProposed, longWordCorrect range.2, h]

theorem emptyMask (y : Word) : bzhiProposed y 0#64 = some 0#64 := by
  have := longWordCorrect (w := 0) (by omega) y
  rw [bzhiProposed]
  exact this.trans (congrArg some (by rw [BitVec.eq_nil (y.setWidth 0)]; rfl))

theorem emptyWord {s : SBits} {a : BitVec 0} (h : Rep s a) : s = undefinedSbits := by
  have b := h.bits
  rw [BitVec.eq_nil a] at b
  cases s; simp_all [undefinedSbits]; exact h.len

theorem emptyRep (a : BitVec 0) : Rep undefinedSbits a :=
  ⟨by omega, rfl, by rw [BitVec.eq_nil a]; rfl⟩

theorem proposedArithmetic {w : Nat} {s t : SBits} {a b : BitVec w} (hs : Rep s a)
    (ht : Rep t b) :
    (∃ r, notProposed s = some r ∧ Rep r (~~~a)) ∧
    (∃ r, addProposed s t = some r ∧ Rep r (a + b)) ∧
    (∃ r, subProposed s t = some r ∧ Rep r (a - b)) := by
  by_cases pos : 1 ≤ w
  · have m : bzhiProposed ones s.len = bzhi ones s.len := by
      rw [hs.len, fullMask pos hs.fits]
      exact bzhiCompatible _ _ _ (fullMask pos hs.fits)
    simp only [notProposed, addProposed, subProposed, m]
    exact ⟨notCorrect hs pos, addCorrect hs ht pos, subCorrect hs ht pos⟩
  · obtain rfl : w = 0 := by omega
    rw [emptyWord hs, emptyWord ht]
    exact ⟨⟨_, by decide, emptyRep _⟩, ⟨_, by decide, emptyRep _⟩, ⟨_, by decide, emptyRep _⟩⟩

theorem shiftCompatible (x n : Word) (h : n.toNat < 64) : appendShift x n = shl x n := by
  rw [appendShift, if_neg]
  intro g; rw [BitVec.le_def] at g; exact absurd g (Nat.not_le_of_lt h)

theorem proposedAppend {u v : Nat} {s t : SBits} {a : BitVec u} {b : BitVec v}
    (hs : Rep s a) (ht : Rep t b) (total : u + v ≤ 64) :
    ∃ r, appendProposed s t = some r ∧ Rep r (a ++ b) := by
  by_cases short : v < 64
  · have same : appendProposed s t = appendSS s t := by
      rw [appendProposed, appendSS, shiftCompatible _ _ (by rw [repLen ht]; exact short)]
    rw [same]; exact appendSSCorrect hs ht short total
  · obtain rfl : v = 64 := by omega
    obtain rfl : u = 0 := by omega
    refine ⟨t, ?_, total, by rw [ht.len], ?_⟩
    · rw [appendProposed, emptyWord hs, ht.len, appendShift, if_pos (by decide)]
      cases t; simp [undefinedSbits] at *; exact ht.len.symm
    · rw [ht.bits]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, if_pos hi]

#print axioms zeroUndefined
#print axioms targetAgrees
#print axioms zeroTarget
#print axioms emptyNot
#print axioms emptyNotWrong
#print axioms emptyArithmetic
#print axioms wideUndefined
#print axioms wideTarget
#print axioms overflow
#print axioms undefinedPositive
#print axioms longTooWide
#print axioms equalityLimits
#print axioms machineLimits
#print axioms bzhiCompatible
#print axioms emptyMask
#print axioms emptyWord
#print axioms emptyRep
#print axioms proposedArithmetic
#print axioms shiftCompatible
#print axioms proposedAppend
end NiuePay.RuntimeRepairDefects
