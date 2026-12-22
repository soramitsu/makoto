import Lean.Elab.Tactic.Basic
open Lean Meta Elab Tactic
elab "kernel_refl" : tactic => do
  let goal ← getMainGoal
  let some (_,lhs,_) := (← goal.getType).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl lhs)
  replaceMainGoal []
