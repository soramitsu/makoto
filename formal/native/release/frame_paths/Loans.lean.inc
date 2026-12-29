import Lean
set_option linter.unusedVariables false
def wellPlaced (sp depth disp size align : Nat) : Prop :=
  sp-depth ≤ sp-disp ∧ sp-disp+size ≤ sp ∧ sp-disp+size < 2^64 ∧ (sp-disp) % align = 0
