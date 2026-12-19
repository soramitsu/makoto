import Lean.Elab.Tactic.Basic
import Lean.Meta.AppBuilder
import ResidualPublicationCode

namespace NiuePay.A64.Residual.Publication
open NiuePay.Batch Adaptive
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32768

def row (h : Head) (n : Lengths) (s d : Totals) (i : Word) (r : Row) : Stores.Result :=
  let state : LogState := ⟨Physical.resume h d,[]⟩
  match h with
  | .regular => at761 (Physical.fast n s i r) state
  | .mixed => at805 (Physical.fast n s i r) state
  | .checked => at84 ⟨.checked,n,s,i,r,0⟩ state

-- No premise about the shape, cursor, or current totals is needed.
-- Both sides use the descriptor length actually live in X19.
theorem regularTrace (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    row .regular n s d i r =
      (Physical.at761 (Physical.fast n s i r) (Physical.resume .regular d)).map Stores.rowLog := by
  conv => rhs; rw [Physical.regular, Regular.regularLifted]
  conv => rhs; simp only [Regular.decision, Regular.finish, apply_ite (Option.map Stores.rowLog)]
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected an equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

theorem mixedTrace (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    row .mixed n s d i r =
      (Physical.at805 (Physical.fast n s i r) (Physical.resume .mixed d)).map Stores.rowLog := by
  conv => rhs; rw [Physical.mixed, lifted]
  conv => rhs; simp only [tree, apply_ite (Option.map Stores.rowLog)]
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected an equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

theorem checkedTrace (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    row .checked n s d i r =
      (Physical.at84 ⟨.checked,n,s,i,r,0⟩ (Physical.resume .checked d)).map Stores.rowLog := by
  conv => rhs; rw [Physical.checked, Checked.lifted]
  conv => rhs; simp only [Checked.decision, Checked.transfer, Checked.charge, Checked.commit,
    apply_ite (Option.map Stores.rowLog)]
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected an equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

#print axioms regularTrace
#print axioms mixedTrace
#print axioms checkedTrace
end NiuePay.A64.Residual.Publication
