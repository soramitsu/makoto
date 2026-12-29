import DataRankedAbsorbFill
import DataRankedDigitCases

/-! Changing state in a recursive call is allowed on either rule.
    The checked predecessor still has to reach the intended parameter. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls.Absorbing
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def product (i : Nat) (factor : Spec) (amount := "1") : SpecFn :=
  let call := math (.Call i [x 0,sub 1 amount])
  let branch := math (.Binary .Mul factor call)
  let eq := prop (.Binary .Eq (x 1) (lit "0"))
  let f := decl "product" [0,1] (math (.If eq (lit "1") branch))
  {f with ret := .MathInt}

def conjunction (i : Nat) (counter : Spec) (other : Spec) : SpecFn :=
  let call := prop (.Call i [counter,other])
  let branch := prop (.Binary .And (prop (.Binary .Gt (x 1) (lit "0"))) call)
  let eq := prop (.Binary .Eq (x 0) (lit "0"))
  decl "and" [0,1] (prop (.If eq (prop (.Bool true)) branch))

def pair : Program :=
  ⟨"absorb",["main"],[],[],[product 0 (x 0),
    conjunction 1 (sub 0 "1") (math (.Binary .Add (x 1) (lit "1")))],[],[],[],none⟩

theorem complete : Absorb.complete pair plan = true := by cbv

theorem equations : ∃ M, Follows pair M := Absorb.modeled complete

theorem bad :
    (Absorb.read 0 (product 1 (x 0))).isNone = true ∧
    (Absorb.read 0 (product 0 (x 0) "0")).isNone = true ∧
    (Absorb.read 0 (product 0 (math (.Call 1 [])))).isNone = true ∧
    (Absorb.read 1 (conjunction 0 (sub 0 "1") (x 1))).isNone = true ∧
    (Absorb.read 1 (conjunction 1 (sub 1 "1") (x 1))).isNone = true ∧
    (Absorb.read 1 (conjunction 1 (x 0) (sub 0 "1"))).isNone = true ∧
    (Absorb.read 1 (conjunction 1 (sub 0 "1") (math (.Call 0 [])))).isNone = true ∧
    Absorb.check pair (fun _ => true) plan = false := by cbv

#print axioms complete
#print axioms equations
#print axioms bad
end Makoto.S1.Raw.Full.Goal.Ranked.Controls.Absorbing
