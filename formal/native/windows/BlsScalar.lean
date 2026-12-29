import Std

/- The value returned by check_mod_256 in blst's two Win64 assembler
   implementations. Model the four loaded little-endian limbs. The x64
   carry flag records a borrow and the ARM64 carry flag records no borrow.
   provider_cases/src/scalar.mkt checks the routine and the order loaded by its caller. -/
namespace Windows.BlsScalar

abbrev Limb := BitVec 64

structure Scalar where
  a : Limb
  b : Limb
  c : Limb
  d : Limb

def value (s : Scalar) : Nat :=
  s.a.toNat + 2^64 * (s.b.toNat + 2^64 * (s.c.toNat + 2^64 * s.d.toNat))

def anyLimb (s : Scalar) := s.a ||| s.b ||| s.c ||| s.d

def sbb (x y : Limb) (borrow : Bool) : Bool :=
  decide (x.toNat < y.toNat + borrow.toNat)

def sbcs (x y : Limb) (carry : Bool) : Bool :=
  decide (2^64 ≤ x.toNat + (2^64 - 1 - y.toNat) + carry.toNat)

def x64 (s p : Scalar) : Limb :=
  let cf := sbb s.a p.a false
  let cf := sbb s.b p.b cf
  let cf := sbb s.c p.c cf
  let cf := sbb s.d p.d cf
  let mask : Limb := 0 - BitVec.ofNat 64 cf.toNat
  let rax := anyLimb s
  (if rax ≠ 0 then 1 else rax) &&& mask

def arm64 (s p : Scalar) : Limb :=
  let c := sbcs s.a p.a true
  let c := sbcs s.b p.b c
  let c := sbcs s.c p.c c
  let c := sbcs s.d p.d c
  let mask : Limb := 0 - BitVec.ofNat 64 (!c).toNat
  (if anyLimb s ≠ 0 then 1 else 0) &&& mask

theorem opposite (x y : Limb) (b : Bool) : sbcs x y (!b) = !sbb x y b := by
  have := y.isLt
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp [sbcs, sbb] <;> omega

theorem same (s p : Scalar) : arm64 s p = x64 s p := by
  simp only [arm64, x64]
  rw [show true = !false from rfl, opposite, opposite, opposite, opposite]
  simp only [Bool.not_not]
  by_cases h : anyLimb s = 0
  · rw [h]
  · rw [if_pos h, if_pos h]

theorem nonzero (s : Scalar) : anyLimb s = 0 ↔ value s = 0 := by
  have h : anyLimb s = 0 ↔ s.a = 0 ∧ s.b = 0 ∧ s.c = 0 ∧ s.d = 0 := by
    change (_ ||| _ ||| _ ||| _) = 0#64 ↔ _
    simp only [BitVec.or_eq_zero_iff, and_assoc]
    rfl
  rw [h]
  have zero (x : Limb) : x = 0 ↔ x.toNat = 0 := by
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [value, zero]
  omega

theorem borrow (s p : Scalar) :
    sbb s.d p.d (sbb s.c p.c (sbb s.b p.b (sbb s.a p.a false))) = true ↔
      value s < value p := by
  have := s.a.isLt
  have := s.b.isLt
  have := s.c.isLt
  have := p.a.isLt
  have := p.b.isLt
  have := p.c.isLt
  unfold sbb value
  simp only [decide_eq_true_eq, Bool.toNat_false, Nat.add_zero]
  have bit (a : Bool) : a.toNat = if a then 1 else 0 := by cases a <;> rfl
  simp only [bit, decide_eq_true_eq]
  split <;> split <;> split <;> omega

def result (s p : Scalar) : Limb :=
  if 0 < value s ∧ value s < value p then 1 else 0

theorem x64_correct (s p : Scalar) : x64 s p = result s p := by
  simp only [x64, result]
  by_cases h : value s < value p
  · rw [(borrow s p).mpr h]
    by_cases hz : value s = 0
    · rw [(nonzero s).mpr hz]
      simp [hz]
    · rw [if_pos (mt (nonzero s).mp hz), if_pos ⟨by omega, h⟩]
      rfl
  · rw [Bool.eq_false_iff.mpr (mt (borrow s p).mp h)]
    simp [h]

theorem arm64_correct (s p : Scalar) : arm64 s p = result s p := by
  rw [same, x64_correct]

end Windows.BlsScalar
