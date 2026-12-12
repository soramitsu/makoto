/- A symbolic run can have a very large proof term. Check short sequences
   independently and compose them with the original Finishes relation. -/
import Symbolic

namespace Windows

def forward (p : Image) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => match step p s with
    | some (.inr t) => forward p n t
    | _ => none

theorem finishes_forward {p : Image} {s t : State} {o : Observation} {n : Nat}
    (h : forward p n s = some t) (k : Finishes p t o) : Finishes p s o := by
  induction n generalizing s with
  | zero => simp [forward] at h; exact h.symm ▸ k
  | succ n ih =>
    unfold forward at h
    split at h
    · exact .next (by assumption) (ih h)
    · contradiction

open Lean Meta Elab Tactic

-- Quantify over the symbolic input bytes in each auxiliary theorem.
-- mkAuxLemma submits the equality and its entire CBV proof to the kernel.
private def recordEq (lhs rhs prf : Lean.Expr) : MetaM Lean.Expr := do
  let eq ← mkEq lhs rhs
  let args ← getLocalHyps
  let n ← mkAuxLemma [] (← mkForallFVars args eq) (← mkLambdaFVars args prf)
  return mkAppN (mkConst n) args

-- Stop on the first block that cannot complete. It must contain a
-- successful exit proved by run_sound. The remaining goal equates
-- the computed observation with the claimed one.
elab "execute_entry" : tactic => withMainContext do
  let mut g ← getMainGoal
  let block := 24
  for _ in [:100] do
    let ty ← instantiateMVars (← g.getType)
    let_expr Finishes p s o := ty | throwError "expected a Windows.Finishes goal"
    let e := mkApp3 (mkConst ``forward) p (toExpr block) s
    let .step t prf _ _ ← Lean.Meta.Tactic.Cbv.cbvEntry e | throwError "block did not reduce"
    if t.isAppOf ``Option.none then
      let lhs := mkApp3 (mkConst ``Windows.run) p (toExpr block) s
      let .step r last _ _ ← Lean.Meta.Tactic.Cbv.cbvEntry lhs | throwError "exit did not reduce"
      let_expr Option.some _ obs := r | throwError "execution stopped without an observation"
      let proof ← recordEq lhs r last
      let next ← mkFreshExprSyntheticOpaqueMVar (← mkEq obs o)
      let finish := mkApp5 (mkConst ``run_sound) p s (toExpr block) obs proof
      g.assign (← mkEqMP (← mkCongrArg (mkApp2 (mkConst ``Finishes) p s) next) finish)
      replaceMainGoal [next.mvarId!]
      return
    let_expr Option.some _ state := t | throwError "symbolic transition did not resolve"
    let proof ← recordEq e t prf
    let next ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Finishes) p state o)
    g.assign (mkApp7 (mkConst ``finishes_forward) p s state o (toExpr block) proof next)
    g := next.mvarId!
  throwError "symbolic execution exhausted its step bound"

end Windows
