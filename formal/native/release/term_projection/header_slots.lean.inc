namespace @0@
@4@
def domain @1@ : Bool :=
@3@  @5@
def guards @1@ : Bool :=
@3@  @6@
def windows @1@ : List Window :=
@3@  @7@
theorem checked @1@ (valid : domain @2@ = true) :
    guards @2@ = true ∧ (windows @2@).all (fits out capacity) = true := by
  unfold domain at valid
  unfold guards windows fits
  simp only [List.all_cons, List.all_nil]
  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 180})

theorem savedBytes @1@ (top : Addr)
    (valid : domain @2@ = true) (separate : out+capacity ≤ top-8 ∨ top ≤ out)
    (a b : Mem) (trace : Effects (windows @2@) a b)
    (p : Addr) (lo : top-8 ≤ p) (hi : p < top) : b p = a p := by
  apply outside trace (checked @2@ valid).2
  rcases separate with hl | hr
  · exact Or.inr (Nat.le_trans hl lo)
  · exact Or.inl (Nat.lt_of_lt_of_le hi hr)
end @0@

open Lean in
run_cmd do
  let allowed ← collectAxioms `@0@.checked
  for dep in ← collectAxioms `@0@.savedBytes do
    unless allowed.contains dep || #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "saved-byte composition introduces a dependency"
