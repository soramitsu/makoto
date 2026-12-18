import Lean.Elab.Tactic.Basic
import Lean.Meta.AppBuilder
import ResidualPhysicalCode

-- Rewrite only the reference program to its decision tree. Supplying
-- Eq.refl directly avoids repeated symbolic reduction by the elaborator.
-- Both the kernel and leanchecker still compare the full addressed program.
namespace NiuePay.A64.Residual.Physical
open NiuePay.Batch
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 32768

theorem checked (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    at84 ⟨.checked,n,s,i,r,0⟩ (resume .checked d) =
      Checked.checked {n with kind := n.flags} s d i r := by
  conv => rhs; rw [Checked.lifted]
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected an equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

#print axioms checked
end NiuePay.A64.Residual.Physical
