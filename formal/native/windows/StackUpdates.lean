import RegisterUpdates
namespace Windows
private theorem put_test (n lo width v i : Nat) :
    (putBits n lo width v).testBit i = if lo ≤ i ∧ i - lo < width then v.testBit (i-lo) else n.testBit i := by
  simp only [putBits, readBits, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : lo ≤ i
  · by_cases h' : i - lo < width
    · have e : lo + (i - lo) = i := by omega
      simp [h, h', e]
    · simp [h, h']
  · simp [h]


private theorem drop_bits (r i a j b v w : Nat) (ok : decide (j ≤ i ∧ i+a ≤ j+b) = true) :
    putBits (putBits r i a v) j b w = putBits r j b w := by
  have := of_decide_eq_true ok
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [put_test]
  split
  · rfl
  split <;> first | rfl | omega

private theorem swap_bits (r i a j b v w : Nat) (ok : decide (i+a ≤ j ∨ j+b ≤ i) = true) :
    putBits (putBits r i a v) j b w = putBits (putBits r j b w) i a v := by
  have := of_decide_eq_true ok
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [put_test]
  split <;> split <;> first | rfl | omega

open Lean Meta Sym

cbv_simproc cbv_eval collapseBits (putBits (putBits _ _ _ _) _ _ _) := fun term => do
  let_expr putBits inner j b w := term | return .rfl
  let_expr putBits r i a v := inner | return .rfl
  let some lo := Sym.getNatValue? i | return .rfl
  let some width := Sym.getNatValue? a | return .rfl
  let some next := Sym.getNatValue? j | return .rfl
  let some size := Sym.getNatValue? b | return .rfl
  let smaller := next ≤ lo && lo + width ≤ next + size
  unless smaller || (v.hasFVar && !w.hasFVar && (lo + width ≤ next || next + size ≤ lo)) do
    return .rfl
  let changed := mkApp4 (mkConst ``putBits) r j b w
  let rhs := if smaller then changed else mkApp4 (mkConst ``putBits) changed i a v
  let lemma := if smaller then ``drop_bits else ``swap_bits
  let pf := mkApp8 (mkConst lemma) r i a j b v w (← Sym.mkEqRefl (toExpr true))
  return .step (← Sym.share rhs) pf

private theorem bit_inside (m lo width i : Nat) (h : lo ≤ i) (h' : i - lo < width) :
    (readBits m lo width).testBit (i-lo) = m.testBit i := by
  simp [readBits, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h', Nat.add_sub_of_le h]

@[cbv_eval] theorem setReg_mask (regs i : Nat) (v : Val) (mask : Nat) :
    setReg regs i v &&& mask =
      if readBits mask (136*i) 136 = 0 then regs &&& mask
      else if readBits mask (136*i) 136 = 2^136 - 1 then setReg (regs &&& mask) i v
      else putBits regs (136*i) 136 v.pack &&& mask := by
  split
  · rename_i zero
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [setReg, Nat.testBit_and, put_test]
    split
    · rename_i inside
      rw [← bit_inside _ _ _ _ inside.1 inside.2, zero]
      simp
    · rfl
  split
  · rename_i full
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [setReg, Nat.testBit_and, put_test]
    split
    · rename_i inside
      rw [← bit_inside _ _ _ _ inside.1 inside.2, full]
      rw [Nat.testBit_two_pow_sub_one]
      simp [inside.2]
    · rfl
  · rfl
end Windows
