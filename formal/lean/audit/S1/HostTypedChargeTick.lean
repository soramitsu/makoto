import HostTypedChargeStep

/-! The scheduler consumes only the charge from the selected frame.
    Scheduling, notifying and replacing a finished task preserve it. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {b other : Raw.Budget} {c : Codes V} {s : System C V} {a : Answer V}
open Registry.Fuel (transitSpent)


def Trace (start : Nat) (b : Raw.Budget) (f : Raw.Budget → System C V) : Prop :=
  start ≤ (f b).pool.spent ∧
  ((f b).pool.stop ≠ .fault .steps →
    (f b).pool.spent ≤ max start b.steps ∧
    ∀ other : Raw.Budget, other.depth = b.depth → (f b).pool.spent ≤ other.steps →
      f other = f b)

private theorem idle (t : Nat) (b : Raw.Budget) (u : System C V)
    (same : u.pool.spent = t) : Trace t b (fun _ => u) :=
  ⟨Nat.le_of_eq same.symm,fun _ => ⟨by rw [same]; exact Nat.le_max_left _ _,fun _ _ _ => rfl⟩⟩

variable [DecidableEq V]

private theorem move (op : Op) (f : Raw.Budget → Raw.Event C)
    (law : Meter s.pool.spent b f) :
    Trace s.pool.spent b (fun d => commit cur p c s a op (f d)) := by
  have spent : (commit cur p c s a op (f b)).pool.spent = (f b).state.ticks :=
    transitSpent _ _ _ _ _ _
  unfold Trace
  rw [spent]
  refine ⟨law.1,fun live => ?_⟩
  have valid : (f b).status ≠ .abort .steps := by
    intro bad
    exact live (by simp only [commit,bad,transit])
  obtain ⟨cost,same⟩ := law.2 valid
  exact ⟨cost,fun d deep room => congrArg (commit cur p c s a op) (same d deep room)⟩

theorem turn (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (a : Answer V) :
    Trace s.pool.spent b (fun d => tick cur p d c s a) := by
  unfold tick
  cases status : s.pool.stop <;> try exact idle _ _ _ rfl
  cases read : s.stack s.pool.current.id with
  | none => exact idle _ _ _ rfl
  | some q =>
    let op := command cur p q
    exact move op _ (step cur p b (advise s.pool a op) {q with ticks := s.pool.spent})

private theorem commitCost (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (s : System C V) (a : Answer V) (op : Op) (e : Raw.Event C) :
    (commit cur p c s a op e).pool.spent = e.state.ticks := transitSpent _ _ _ _ _ _

theorem charge (cur : Raw.Cursor C) (p : Schema.Program) (b other : Raw.Budget)
    (c : Codes V) (s : System C V) (a : Answer V) :
    (tick cur p b c s a).pool.spent = (tick cur p other c s a).pool.spent ∧
      (tick cur p b c s a).pool.spent ≤ s.pool.spent + 1 := by
  unfold tick
  cases s.pool.stop <;> try exact ⟨rfl,Nat.le_succ _⟩
  cases s.stack s.pool.current.id with
  | none => exact ⟨rfl,Nat.le_succ _⟩
  | some q =>
    let op := command cur p q
    simp only [commitCost]
    exact sameCost cur p b other (advise s.pool a op) {q with ticks := s.pool.spent}

#print axioms charge
#print axioms turn
end Makoto.S1.Cooperative.Network.Typed.Charge
