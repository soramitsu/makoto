import ReadExecution
namespace Windows

-- Normalize register updates after a symbolic GetLastError. Each rewrite
-- below has a bitwise proof, including the order of independent updates.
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


private theorem overwrite (r i j : Nat) (v w : Val) :
    setReg (setReg r i v) j w = if i = j then setReg r j w else setReg (setReg r j w) i v := by
  split
  · rename_i hi
    subst i
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [setReg, put_test]
    split <;> rfl
  · rename_i hi
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [setReg, put_test]
    split <;> split <;> first | rfl | omega

private theorem overwriteSame (r i : Nat) (v w : Val) :
    setReg (setReg r i v) i w = setReg r i w := by
  rw [overwrite, if_pos rfl]

private theorem overwriteDiff (r i j : Nat) (v w : Val) (hne : decide (i = j) = false) :
    setReg (setReg r i v) j w = setReg (setReg r j w) i v := by
  rw [overwrite, if_neg (of_decide_eq_false hne)]

open Lean Meta Sym

cbv_simproc cbv_eval collapseReg (setReg (setReg _ _ _) _ _) := fun term => do
  let_expr setReg inner j w := term | return .rfl
  let_expr setReg r i v := inner | return .rfl
  let some a := Sym.getNatValue? i | return .rfl
  let some b := Sym.getNatValue? j | return .rfl
  unless a == b || (v.hasFVar && !w.hasFVar) do return .rfl
  let changed := mkApp3 (mkConst ``setReg) r j w
  let rhs := if a == b then changed else mkApp3 (mkConst ``setReg) changed i v
  let pf ← if a == b then pure (mkApp4 (mkConst ``overwriteSame) r i v w) else do
    pure (mkApp6 (mkConst ``overwriteDiff) r i j v w (← Sym.mkEqRefl (toExpr false)))
  return .step (← Sym.share rhs) pf
end Windows
