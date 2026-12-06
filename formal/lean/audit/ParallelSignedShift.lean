import Lean

/-! Signed right shift in a parallel map. Worker temporaries carry the zero-extended
word in a uint64_t. The caller masks a captured u32 count before passing it to
mk_i_shr. The helper performs a second mask and an unsigned logical shift. -/
namespace Makoto.ParallelSignedShift

abbrev Carrier := BitVec 64

def Supported (w : Nat) := w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64

def wordMask (w : Nat) : Carrier :=
  BitVec.allOnes 64 >>> (((64 : BitVec 32) - BitVec.ofNat 32 w) &&& 63)

def countMask (w : Nat) : Carrier :=
  (((BitVec.ofNat 32 w - 1) &&& 63) : BitVec 32).setWidth 64

def captured (w : Nat) (k : BitVec 32) : Carrier :=
  k.setWidth 64 &&& BitVec.ofNat 64 (w-1)

def helper (w : Nat) (x k : Carrier) : Carrier :=
  let mask := wordMask w
  let count := k &&& countMask w
  if x > (mask >>> 1) then mask ^^^ ((mask ^^^ x) >>> count) else x >>> count

private theorem masks (ok : Supported w) :
    w ≤ 64 ∧
    wordMask w = (BitVec.allOnes w).setWidth 64 ∧
    (wordMask w >>> 1).toNat + 1 = 2^(w-1) ∧
    (countMask w).toNat = w-1 ∧
    (BitVec.ofNat 64 (w-1)).toNat = w-1 := by
  rcases ok with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem reduced (ok : Supported w) (k : Nat) : k &&& (w-1) = k % w := by
  rcases ok with rfl|rfl|rfl|rfl
  · exact Nat.and_two_pow_sub_one_eq_mod k 3
  · exact Nat.and_two_pow_sub_one_eq_mod k 4
  · exact Nat.and_two_pow_sub_one_eq_mod k 5
  · exact Nat.and_two_pow_sub_one_eq_mod k 6

theorem counts (ok : Supported w) (k : BitVec 32) :
    (captured w k &&& countMask w).toNat = k.toNat % w ∧ k.toNat % w < 64 := by
  obtain ⟨le,_,_,inner,outer⟩ := masks ok
  have positive : 0 < w := by rcases ok with rfl|rfl|rfl|rfl <;> decide
  constructor
  · simp only [captured,BitVec.toNat_and,BitVec.toNat_setWidth_of_le (show 32≤64 by decide),
      inner,outer,reduced ok,Nat.mod_mod]
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ positive) le

/-- The entire 64-bit result, including bits above the element width, is the
    zero extension of the arithmetic shift. This holds for every captured u32. -/
theorem release (ok : Supported w) (x : BitVec w) (k : BitVec 32) :
    helper w (x.setWidth 64) (captured w k) = (x.sshiftRight (k.toNat % w)).setWidth 64 := by
  obtain ⟨le,mask,limit,_,_⟩ := masks ok
  have negative : (wordMask w >>> 1) < x.setWidth 64 ↔ x.msb = true := by
    rw [BitVec.msb_eq_decide,decide_eq_true_eq]
    change (wordMask w >>> 1).toNat < (x.setWidth 64).toNat ↔ _
    rw [BitVec.toNat_setWidth_of_le le]
    omega
  unfold helper
  change (if (wordMask w >>> 1) < x.setWidth 64 then wordMask w ^^^ ((wordMask w ^^^ x.setWidth 64) >>>
      (captured w k &&& countMask w).toNat)
    else (x.setWidth 64) >>> (captured w k &&& countMask w).toNat) = _
  simp only [negative,(counts ok k).1]
  rw [mask]
  cases sign : x.msb
  · simp [BitVec.sshiftRight_eq_of_msb_false sign,BitVec.setWidth_ushiftRight le]
  · simp only [if_true,BitVec.sshiftRight_eq_of_msb_true sign]
    rw [←BitVec.setWidth_xor, BitVec.allOnes_xor, ←BitVec.setWidth_ushiftRight le,
      ←BitVec.setWidth_xor, BitVec.allOnes_xor]

/-- The scalar lowering and a literal-count worker pass the count directly to the
    helper. Masking it in the capture list preserves the result even off-domain. -/
theorem scalar_agrees (ok : Supported w) (x : BitVec w) (k : BitVec 32) :
    helper w (x.setWidth 64) (k.setWidth 64) = helper w (x.setWidth 64) (captured w k) := by
  have count : k.setWidth 64 &&& countMask w = captured w k &&& countMask w := by
    apply BitVec.eq_of_toNat_eq
    rw [(counts ok k).1, BitVec.toNat_and, BitVec.toNat_setWidth_of_le (show 32 ≤ 64 by decide),
      (masks ok).2.2.2.1, reduced ok]
  unfold helper
  dsimp only
  rw [count]

/-- Checked dispatch uses the original, unmasked count once the guard has passed. -/
theorem checked (ok : Supported w) (x : BitVec w) (k : BitVec 32) (valid : k.toNat < w) :
    helper w (x.setWidth 64) (captured w k) = (x.sshiftRight k.toNat).setWidth 64 := by
  rw [release ok,Nat.mod_eq_of_lt valid]

open Lean in
run_cmd do
  for th in #[``counts,``release,``scalar_agrees,``checked] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected signed-shift assumption {ax}"

end Makoto.ParallelSignedShift
