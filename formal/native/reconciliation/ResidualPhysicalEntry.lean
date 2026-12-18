import Lean.Elab.Tactic.Basic
import Lean.Meta.AppBuilder
import ResidualPhysicalCode

-- Rewrite only the reference program to its decision tree. Supplying
-- Eq.refl directly avoids repeated symbolic reduction by the elaborator.
-- Both the kernel and leanchecker still compare the full addressed program.
namespace NiuePay.A64.Residual.Physical
open NiuePay.Batch Adaptive
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

def enter (n : Lengths) (s : Totals) (changes : Word) : Option Stop :=
  at0 ⟨.entry,n,s,0,⟨0,0,0,0,0,0,0,0⟩,changes⟩ call

theorem entry (n : Lengths) (s : Totals) (changes : Word) :
    enter n s changes = Residual.entry n s changes := by
  conv => rhs; rw [entryLifted]
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected an equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

#print axioms entry
end NiuePay.A64.Residual.Physical
