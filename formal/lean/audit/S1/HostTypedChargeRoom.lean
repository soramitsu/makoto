import HostTypedChargeEntry
import HostScheduleTerminal

/-! Primitive advice can cause a leaf, bounds or control fault. It
    cannot report a step overrun while the next charge is affordable. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {b other : Raw.Budget} {c : Codes V} {s : System C V} {a : Answer V}
open Raw

private theorem branch (leave : Bool) (d : Nat) (k : Spine C) :
    Raw.unwind leave d k ≠ .error .steps := by
  induction k generalizing d with
  | nil => simp [Raw.unwind]
  | cons top tail ih =>
    cases top with
    | block => exact ih _
    | loop l phase fresh =>
      cases d with
      | zero => cases phase <;> simp [Raw.unwind]
      | succ => exact ih _

private theorem planned (p : Schema.Program) (ad : Raw.Advice) (stmt : Stmt) :
    plan p ad stmt ≠ .fault .steps := by
  cases stmt.kind <;> simp only [plan,atom,invoke] <;>
    (repeat' split) <;> simp

private theorem executed (cur : Raw.Cursor C) (b : Raw.Budget)
    (q : Raw.Config C) {op : Raw.Op} (ok : op ≠ .fault .steps) :
    (Raw.act cur b q op).status ≠ .abort .steps := by
  cases op with
  | fault why =>
    intro fail
    cases Raw.Status.abort.inj fail
    exact ok rfl
  | jump d leave =>
    simp only [Raw.act]
    split
    · simp [Raw.moving]
    next why err =>
      intro fail
      cases Raw.Status.abort.inj fail
      exact branch leave d q.live.stack err
  | _ => simp only [Raw.act] <;> (repeat' split) <;> simp [Raw.moving]

theorem room (cur : Raw.Cursor C) (p : Schema.Program) (ad : Raw.Advice)
    (q : Raw.Config C) (enough : q.ticks < b.steps) :
    (Raw.step cur p b ad q).status ≠ .abort .steps := by
  have paid : ¬q.ticks+1 > b.steps := by omega
  unfold Raw.step
  cases q.live.stack with
  | nil => simp [Raw.dispatch,Raw.stop]
  | cons top rest =>
    cases top with
    | block w =>
      simp only [Raw.dispatch,Raw.fetch]
      split
      · simp [Raw.moving]
      split
      · simp
      exact executed _ _ _ (planned _ _ _)
    | loop l phase fresh =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep,if_neg paid] <;>
        (repeat' split) <;> simp [Raw.moving,Raw.stop]

#print axioms room
end Makoto.S1.Cooperative.Network.Typed.Charge
