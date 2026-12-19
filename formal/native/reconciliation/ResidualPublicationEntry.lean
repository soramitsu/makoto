import Lean.Elab.Tactic.Basic
import Lean.Meta.AppBuilder
import ResidualPublicationCode

namespace NiuePay.A64.Residual.Publication
open NiuePay.Batch Adaptive
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def enter (n : Lengths) (s : Totals) (changes : Word) : Stores.Result :=
  at0 ⟨.entry,n,s,0,⟨0,0,0,0,0,0,0,0⟩,changes⟩ ⟨Physical.call,[]⟩

-- Rewrite only the reference tree. Supply ordinary reflexivity to the
-- kernel to avoid repeated symbolic arithmetic during elaboration.
theorem entryTrace (n : Lengths) (s : Totals) (changes : Word) :
    enter n s changes = (Physical.enter n s changes).map Stores.entryLog := by
  conv => rhs; rw [Physical.entry, entryLifted]
  conv => rhs; simp only [Entry.tree, Entry.capacityPath, Entry.fastPath, Entry.slowPath,
    apply_ite (Option.map Stores.entryLog)]
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected an equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

#print axioms entryTrace
end NiuePay.A64.Residual.Publication
