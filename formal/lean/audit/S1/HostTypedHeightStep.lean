import HostTypedChargeExact

/-! The only control event that can exhaust stack depth is pushing
    an activation. It needs the saved length plus two, including
    the active frame. The check happens after the step charge. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Height
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V} {k n d : Nat}

def Event (cap : Nat) (g : Nat → Raw.Event C) : Prop :=
  (g cap).status ≠ .abort .depth ∧
    ((∀ d, g d = g cap) ∨
     ∀ d, (d < cap → (g d).status = .abort .depth) ∧ (cap ≤ d → g d = g cap))

private theorem fixed {cap : Nat} {g : Nat → Raw.Event C}
    (same : ∀ d, g d = g cap) (ok : (g cap).status ≠ .abort .depth) :
    Event cap g := ⟨ok,.inl same⟩

private theorem unwind (leave : Bool) (i : Nat) (stack : Raw.Spine C) :
    Raw.unwind leave i stack ≠ .error .depth := by
  induction stack generalizing i with
  | nil => simp [Raw.unwind]
  | cons top tail ih =>
    cases top with
    | block => exact ih _
    | loop l phase fresh =>
      cases i with
      | zero => cases phase <;> simp [Raw.unwind]
      | succ => exact ih _

private theorem planned (p : Schema.Program) (ad : Raw.Advice) (stmt : Stmt) :
    Raw.plan p ad stmt ≠ .fault .depth := by
  cases stmt.kind <;> simp only [Raw.plan,Raw.atom,Raw.invoke] <;> (repeat' split) <;> simp

private theorem eventAt (cur : Raw.Cursor C) (k : Nat) (q : Raw.Config C)
    {op : Raw.Op} (ok : op ≠ .fault .depth) :
    Event (q.saved.length+2) (fun d => Raw.act cur ⟨k,d⟩ q op) := by
  cases op with
  | call fid lock fold code =>
    constructor
    · simp [Raw.act]
    right
    intro d
    constructor
    · intro small
      simp [Raw.act,show q.saved.length+1 ≥ d by omega]
    intro enough
    simp [Raw.act,show ¬q.saved.length+1 ≥ d by omega]
  | jump i leave =>
    refine fixed (fun _ => rfl) ?_
    simp only [Raw.act]
    split
    · simp [Raw.moving]
    next why err =>
      intro fail
      cases Raw.Status.abort.inj fail
      exact unwind leave i q.live.stack err
  | fault why =>
    refine fixed (fun _ => rfl) ?_
    intro bad
    cases Raw.Status.abort.inj bad
    exact ok rfl
  | _ => refine fixed (fun _ => rfl) ?_ <;> simp only [Raw.act] <;> (repeat' split) <;> simp [Raw.moving]

theorem event (cur : Raw.Cursor C) (p : Schema.Program) (k : Nat)
    (ad : Raw.Advice) (q : Raw.Config C) :
    Event (q.saved.length+2) (fun d => Raw.step cur p ⟨k,d⟩ ad q) := by
  simp only [Raw.step]
  cases q.live.stack with
  | nil => exact fixed (fun _ => rfl) (by simp [Raw.dispatch,Raw.stop])
  | cons head rest =>
    cases head with
    | block w =>
      simp only [Raw.dispatch]
      cases cur.fetch w with
      | none => exact fixed (fun _ => rfl) (by simp [Raw.fetch,Raw.moving])
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [Raw.fetch]
        by_cases wait : (Raw.locking stmt && !q.live.waited && ad.moreTasks) = true
        · simp only [if_pos wait]
          exact fixed (fun _ => rfl) (by simp)
        simp only [if_neg wait]
        let u := {q with live := {q.live with stack := .block next :: rest, waited := false}, ticks := q.ticks+1}
        by_cases high : q.ticks+1 > k
        · simp only [if_pos high]
          exact fixed (fun _ => rfl) (by simp [Raw.stop])
        simp only [if_neg high]
        exact eventAt cur k u (planned p ad stmt)
    | loop l phase fresh =>
      cases phase with
      | top =>
        refine fixed (fun _ => rfl) ?_
        simp only [Raw.dispatch,Raw.phaseStep]
        split <;> simp [Raw.moving,Raw.stop]
      | head =>
        cases failed : ad.failed <;> cases branch : ad.condition <;>
          simp only [Raw.dispatch,Raw.phaseStep,failed,branch] <;>
          exact fixed (fun _ => rfl) (by simp [Raw.moving,Raw.stop])
      | body => exact fixed (fun _ => rfl) (by simp [Raw.dispatch,Raw.phaseStep,Raw.moving])

#print axioms event
end Makoto.S1.Cooperative.Network.Typed.Charge.Height
