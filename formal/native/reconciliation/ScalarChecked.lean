import ScalarScan

namespace NiuePay.Scalar
open ExecutionOperands
set_option autoImplicit false

def passes (e : Inputs) : Gate → Option Bool
  | .any => some true
  | .immh => (field e 19 4 (by decide)).dst.map (·.toNat != 0)
  | .imm3H => (field e 19 3 (by decide)).dst.map (·.toNat != 0)
  | .imm5 => do
    let x ← (field e 16 5 (by decide)).dst
    let size ← scan true 5 x.toNat 0 6
    return !(decide (size > 3))

theorem domain (e : Inputs) (g : Gate) : passes e g = some true ↔ admissible e g := by
  cases g with
  | any | immh | imm3H => simp [passes, Twin.agreement, admissible]
  | imm5 =>
    simp [passes, Twin.agreement, (low_all _).1, admissible, ← (low_all _).2]
    omega

theorem throws (e : Inputs) (g : Gate) : passes e g = some false ↔ ¬admissible e g := by
  rw [← domain]
  have total : passes e g ≠ none := by
    cases g with
    | any | immh | imm3H => simp [passes,Twin.agreement]
    | imm5 =>
      simp [passes,Twin.agreement,(low_all _).1]
  cases h : passes e g with
  | none => contradiction
  | some b => cases b <;> decide

theorem both (s : Shape) (e : Inputs) (ok : passes e s.guard = some true) :
    ∃ v, (s.run e ((domain e _).mp ok)).src = v ∧
      (s.run e ((domain e _).mp ok)).dst = some v :=
  ⟨_,rfl,exact_value _ _ _⟩

/-- A concrete bit or Boolean result refines the unconstrained Sail choice. -/
theorem chosenZero (w : Nat) :
    ∃ x : BitVec w, (packWord (bits w 0 (Nat.two_pow_pos w))).dst =
      some (.word w x.toNat) := by
  rw [Twin.agreement]
  exact ⟨_,rfl⟩

theorem chosenFalse : ∃ b, (flag (literal false)).dst = some (.boolVal b) :=
  ⟨false,rfl⟩

theorem boundaries :
    getSigned (2^63) = none ∧ getSigned (-(2^63)) = some (-(2^63)) ∧
    scan false 4 0 3 5 = some (-1) ∧ scan true 5 16 0 6 = some 4 ∧
    scan true 5 0 0 5 = none ∧ scan true 5 0 0 6 = some 5 ∧
    setHigh 4 8 4 = 248 ∧ replicateBits 3 5 3 = 365 ∧
    pack 6 (123 <<< 2) = 44 := by decide

#print axioms domain
#print axioms throws
#print axioms both
#print axioms chosenZero
#print axioms chosenFalse
#print axioms boundaries
end NiuePay.Scalar
