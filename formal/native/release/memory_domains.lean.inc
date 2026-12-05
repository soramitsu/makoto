import Std.Tactic

set_option linter.unusedVariables false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def W : Nat := 2^64
private def wadd (a b : Nat) := if a+b < W then a+b else a+b-W
private def wsub (a b : Nat) := if b ≤ a then a-b else W+a-b

private theorem overlappingField (base cap start extra n : Nat)
    (valid : base + cap < W) (fits : start + extra + n ≤ cap)
    (right : 0 < extra) (overlap : extra < n) :
    base ≤ base+start ∧ base+start < base+start+extra ∧
    base+start+extra < base+start+n ∧ base+start+n ≤ base+cap ∧
    base+start+extra+n ≤ base+cap ∧ base+start+extra+n < W := by omega

private theorem zeroTail (base width start : Nat) (valid : base+width < W)
    (taken : start < width) :
    base ≤ base+start ∧ 0 < width-start ∧
    base+start+(width-start) = base+width ∧ base+start+(width-start) < W := by omega

private theorem stackTail (sp depth block width start : Nat)
    (frame : depth ≤ sp ∧ sp < W ∧ sp % 16 = 0 ∧ depth % 16 = 0)
    (slot : block+width ≤ depth) (taken : start+1 < width) :
    sp-depth ≤ sp-depth+block+start+1 ∧ 0 < width-1-start ∧
    sp-depth+block+start+1+(width-1-start) = sp-depth+block+width ∧
    sp-depth+block+width ≤ sp ∧ sp-depth+block+width < W ∧ (sp-depth)%16 = 0 := by omega
