import Lean.Elab.Tactic.Basic
import Lean.Meta.AppBuilder
import ResidualPhysicalCode

-- Rewrite only the reference program to its decision tree. Supplying
-- Eq.refl directly avoids repeated symbolic reduction by the elaborator.
-- Both the kernel and leanchecker still compare the full addressed program.
namespace NiuePay.A64.Residual.Physical
open NiuePay.Batch Adaptive
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

-- X19 came from the last descriptor. Retain that physical length even
-- though the logical row cut is parameterized by the kind count.
def fast (n : Lengths) (s : Totals) (i : Word) (r : Row) : Context :=
  ⟨.fast, n, s, i, r, 0⟩

theorem regular (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    at761 (fast n s i r) (resume .regular d) =
      Regular.regular {n with kind := n.flags} s d i r := by
  conv => rhs; rw [Regular.regularLifted]
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected an equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

theorem mixed (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    at805 (fast n s i r) (resume .mixed d) =
      run {n with kind := n.flags} s d i r := by
  conv => rhs; rw [lifted]
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected an equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

#print axioms regular
#print axioms mixed
end NiuePay.A64.Residual.Physical
