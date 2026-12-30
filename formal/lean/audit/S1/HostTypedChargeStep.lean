import HostTypedDetachBudget

/-! Count the actual charges of a Core step. This includes unpaid
    loop phases and lock waits. Retaining the call depth and paying
    for the resulting count preserves the entire original event. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {b other : Raw.Budget} {c : Codes V} {s : System C V} {a : Answer V}

private theorem actCost (cur : Raw.Cursor C) (b : Raw.Budget) (q : Raw.Config C)
    (op : Raw.Op) : (Raw.act cur b q op).state.ticks = q.ticks := by
  cases op <;> simp only [Raw.act,Raw.moving,Raw.stop,Raw.Config.set] <;>
    (repeat' split) <;> rfl

private theorem actDepth (cur : Raw.Cursor C) (q : Raw.Config C)
    (op : Raw.Op) (depth : other.depth = b.depth) :
    Raw.act cur other q op = Raw.act cur b q op := by
  cases op <;> try rfl
  simp only [Raw.act,depth]

def Meter (start : Nat) (b : Raw.Budget) (f : Raw.Budget → Raw.Event C) : Prop :=
  start ≤ (f b).state.ticks ∧
  ((f b).status ≠ .abort .steps →
    (f b).state.ticks ≤ max start b.steps ∧
    ∀ other : Raw.Budget, other.depth = b.depth → (f b).state.ticks ≤ other.steps →
      f other = f b)

private theorem free (t : Nat) (b : Raw.Budget) (e : Raw.Event C)
    (same : e.state.ticks = t) : Meter t b (fun _ => e) :=
  ⟨Nat.le_of_eq same.symm,fun _ => ⟨by rw [same]; exact Nat.le_max_left _ _,fun _ _ _ => rfl⟩⟩

private theorem pay (t : Nat) (b : Raw.Budget) (q : Raw.Config C)
    (f : Raw.Budget → Raw.Event C) (ticks : q.ticks = t+1)
    (cost : ∀ d, (f d).state.ticks = q.ticks)
    (same : ∀ d : Raw.Budget, d.depth = b.depth → f d = f b) :
    Meter t b (fun d => if q.ticks > d.steps then Raw.stop .steps q else f d) := by
  unfold Meter
  by_cases out : q.ticks > b.steps
  · simp only [if_pos out,Raw.stop]
    exact ⟨by omega,fun no => False.elim (no rfl)⟩
  simp only [if_neg out,cost]
  refine ⟨by omega,fun _ => ⟨by omega,?_⟩⟩
  intro d deep room
  rw [if_neg (by omega),same d deep]

theorem step (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (ad : Raw.Advice) (q : Raw.Config C) :
    Meter q.ticks b (fun d => Raw.step cur p d ad q) := by
  simp only [Raw.step]
  cases q.live.stack with
  | nil => exact free _ _ _ rfl
  | cons head rest =>
    cases head with
    | block w =>
      simp only [Raw.dispatch]
      cases cur.fetch w with
      | none => exact free _ _ _ rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [Raw.fetch]
        by_cases wait : (Raw.locking stmt && !q.live.waited && ad.moreTasks) = true
        · simp only [if_pos wait]
          exact free _ _ _ rfl
        simp only [if_neg wait]
        let u := {q with live := {q.live with stack := .block next :: rest, waited := false}, ticks := q.ticks + 1}
        exact pay q.ticks b u (fun d => Raw.act cur d u (Raw.plan p ad stmt)) rfl
          (fun d => actCost _ _ _ _) (fun _ h => actDepth _ _ _ h)
    | loop l phase fresh =>
      cases phase with
      | top =>
        simp only [Raw.dispatch,Raw.phaseStep]
        let u := {q with ticks := q.ticks+1}
        exact pay q.ticks b u (fun _ => Raw.moving .enter u
          (.block (cur.start l.head) :: .loop l .head false :: rest))
          rfl (fun _ => rfl) (fun _ _ => rfl)
      | head =>
        cases fail : ad.failed <;> cases branch : ad.condition <;>
          simp [Raw.dispatch, Raw.phaseStep, fail, branch] <;> exact free _ _ _ rfl
      | body => exact free _ _ _ rfl

/-- At a common configuration, the decision to charge is independent
    of both ceilings, even when this is the instruction that aborts. -/
theorem sameCost (cur : Raw.Cursor C) (p : Schema.Program) (b other : Raw.Budget)
    (ad : Raw.Advice) (q : Raw.Config C) :
    (Raw.step cur p b ad q).state.ticks = (Raw.step cur p other ad q).state.ticks ∧
      (Raw.step cur p b ad q).state.ticks ≤ q.ticks + 1 := by
  unfold Raw.step
  cases q.live.stack with
  | nil => exact ⟨rfl,Nat.le_succ _⟩
  | cons head rest =>
    cases head with
    | block w =>
      simp only [Raw.dispatch,Raw.fetch]
      split
      · exact ⟨rfl,Nat.le_succ _⟩
      split
      · exact ⟨rfl,Nat.le_succ _⟩
      split <;> split <;> simp [Raw.stop,actCost]
    | loop l phase fresh =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] <;>
        (repeat' split) <;> simp [Raw.stop,Raw.moving,Raw.Config.set]

#print axioms sameCost
#print axioms step
end Makoto.S1.Cooperative.Network.Typed.Charge
