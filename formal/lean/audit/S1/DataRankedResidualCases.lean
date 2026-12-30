import DataRankedIndependent
import DataRankedCases

/-! The middle equation calls the other two. Its own unguarded
    recurrence is left open. The first equation is closed and the
    last is determined once the middle answers have been chosen. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def division (op : SpecBinOp) (d : String) (source tail : Nat) : Program :=
  let cut := prop (.Binary op (x 0) (lit "2"))
  let divide : Spec := ⟨.Binary .Div (x source) (lit d),.MathInt,sp⟩
  let first := decl "first" [0] (prop (.If cut (prop (.Bool false)) (prop (.Call 0 [divide]))))
  let cycle := decl "cycle" [0] (prop (.If (prop (.Call 0 [x 0]))
    (prop (.Call 1 [x 0])) (prop (.Call 2 [x 0]))))
  let last := decl "last" [0] (prop (.Call tail [x 0]))
  ⟨"division",["main"],[],[],[first,cycle,last],[],[],[],none⟩

def ordered : Plan := ⟨fun i => if i == 1 then 0 else 1,fun _ => 0⟩
def cycleOnly (i : Nat) : Bool := i == 1
def separate (i : Nat) : Bool := i != 0

theorem reduced :
    Residual.check (division .Lt "2" 0 1) cycleOnly ordered = true ∧
    Independent.check (division .Lt "2" 0 1) separate ordered = true := by cbv

theorem reducedPossible : (∃ M, Follows (division .Lt "2" 0 1) M) ↔
    ∃ b, Extend.Holds (division .Lt "2" 0 1) cycleOnly
      (Residual.fill (division .Lt "2" 0 1) cycleOnly ordered b) :=
  Residual.possible reduced.1

theorem reducedRefusals :
    Independent.check (division .Lt "2" 0 1) cycleOnly ordered = false ∧
    Residual.check (division .Lt "2" 0 1) (fun _ => false) ordered = false ∧
    Residual.check (division .Lt "2" 0 3) separate ordered = false ∧
    Residual.check (division .Gt "2" 0 1) cycleOnly ordered = false ∧
    Residual.check (division .Lt "1" 0 1) cycleOnly ordered = false ∧
    Residual.check (division .Lt "0" 0 1) cycleOnly ordered = false ∧
    Residual.check (division .Lt "-1" 0 1) cycleOnly ordered = false ∧
    Residual.check (division .Lt "2" 1 1) cycleOnly ordered = false := by cbv

#print axioms reduced
#print axioms reducedPossible
#print axioms reducedRefusals
end Makoto.S1.Raw.Full.Goal.Ranked.Controls
