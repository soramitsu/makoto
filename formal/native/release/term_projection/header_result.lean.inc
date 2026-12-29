namespace @0@
@4@
def domain @1@ : Bool :=
@3@  @5@
def paths @1@ : Bool :=
@3@  @6@
def windows @1@ : List Window :=
@3@  @7@
theorem checked @1@ (valid : domain @2@ = true) :
    paths @2@ = true ∧ (windows @2@).all (fits result 32) = true := by
  unfold domain at valid
  unfold paths windows fits
  simp only [List.all_cons, List.all_nil]
  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})

theorem savedBytes @1@ (top : Addr)
    (valid : domain @2@ = true) (separate : result+32 ≤ top-8 ∨ top ≤ result)
    (a b : Mem) (effects : Uses (windows @2@) a b)
    (p : Addr) (lo : top-8 ≤ p) (hi : p < top) : b p = a p := by
  apply outsideAny effects (checked @2@ valid).2
  rcases separate with l|r
  · exact Or.inr (Nat.le_trans l lo)
  · exact Or.inl (Nat.lt_of_lt_of_le hi r)
end @0@
open Lean in
run_cmd do
  let allowed ← collectAxioms `@0@.checked
  for dep in ← collectAxioms `@0@.savedBytes do
    unless allowed.contains dep || #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "unexpected bounded header composition dependency"
