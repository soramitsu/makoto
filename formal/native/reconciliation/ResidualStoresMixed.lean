import Lean.Elab.Tactic.Basic
import Lean.Meta.AppBuilder
import ResidualStoresCuts

/-!
The mixed path includes the conservation and receipt checks before
either a backedge or the common publication blocks. Keep the reference
decision on the right, so rewriting cannot touch the instrumented code.
-/
namespace NiuePay.A64.Residual.Stores
open NiuePay.Batch
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem mixedTrace (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    Fast.run n s d i r = (run n s d i r).map rowLog := by
  conv => rhs; rw [lifted]
  conv => rhs; simp only [tree, apply_ite (Option.map rowLog)]
  -- The elaborator unfolds symbolic Nat subtraction for these operands
  -- until its recursion limit. Supply the ordinary Eq.refl proof term
  -- directly. The kernel must still check definitional equality of the
  -- two sides, and leanchecker replays that check independently.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, _, rhs) := (← g.getType).eq? | throwError "expected an equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

#print axioms mixedTrace
end NiuePay.A64.Residual.Stores
