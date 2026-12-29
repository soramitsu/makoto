import HostCellRelayOwners

/-! A change to another task's continuation commutes with every
    selected worker turn. This holds for failures too. It is specific
    to editing a live slot without changing the shared cells. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Mutex.Accept
open Mutex (Start Table)
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {a u : Table}
    {n i tag : Nat} {q : Start}

private theorem distinct {α : Type} (t : Tasks.Table α) (x y : Option α) (ne : i ≠ 2) :
    (t.put i x).put 2 y = (t.put 2 y).put i x := by
  unfold Tasks.Table.put
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp [ne]
  simp [h]

private theorem access (ne : i ≠ 2) :
    (a.resume i tag q).tasks.read 2 = a.tasks.read 2 := by
  simp [Tasks.Pool.resume,Tasks.Table.put,ne.symm]

private theorem cell {j k t} :
    Tasks.Selection.readCell (a.resume i tag q) j k t = Tasks.Selection.readCell a j k t := rfl

private theorem inside {α : Type} {x : Option α} {f g : α → Option Table}
    {edit : Table → Table} (h : ∀ y, g y = (f y).map edit) :
    x.bind g = (x.bind f).map edit := by
  cases x with
  | none => rfl
  | some y => exact h y

theorem lock (p : Schema.Program) (b : Raw.Budget) (n : Nat) (a : Table)
    (ne : i ≠ 2) (tag : Nat) (q : Start) :
    Continuous.applyAt p b n (a.resume i tag q) 2 =
      (Continuous.applyAt p b n a 2).map (fun t => t.resume i tag q) := by
  simp only [Continuous.applyAt,access ne,Option.bind_eq_bind,cell]
  apply inside
  intro v
  split <;> try rfl
  apply inside
  intro d
  apply inside
  intro old
  apply inside
  intro valid
  split <;> try rfl
  apply inside
  intro ticks
  simp only [Option.pure_def,Option.map_some,Continuous.publish,Tasks.Pool.replaceCell,
    Tasks.Pool.resume,distinct _ _ _ ne]

theorem next (p : Schema.Program) (b : Raw.Budget) (a : Table)
    (ne : i ≠ 2) (tag : Nat) (q : Start) :
    Continuous.Rounds.next p b (a.resume i tag q) =
      (Continuous.Rounds.next p b a).map (fun t => t.resume i tag q) := by
  simp only [Continuous.Rounds.next,access ne,Option.bind_eq_bind,cell]
  apply inside
  intro v
  split <;> try rfl
  apply inside
  intro step
  cases step with
  | lock n => exact lock p b n a ne tag q
  | add n =>
    apply inside
    intro d
    apply inside
    intro old
    split <;> try rfl
    apply inside
    intro valid
    simp only [Option.pure_def,Option.map_some,EchoCounter.after,Tasks.Pool.replaceCell,
      Tasks.Pool.resume,distinct _ _ _ ne]
  | retire =>
    apply inside
    intro z
    simp only [Option.pure_def,Option.map_some,Tasks.Pool.resume,distinct _ _ _ ne]

theorem commute (p : Schema.Program) (b : Raw.Budget) (n : Nat) (a : Table)
    (ne : i ≠ 2) (tag : Nat) (q : Start) :
    Continuous.Rounds.trace p b n (a.resume i tag q) =
      (Continuous.Rounds.trace p b n a).map (fun t => t.resume i tag q) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Continuous.Rounds.trace,Continuous.Rounds.trace,next p b a ne]
    cases Continuous.Rounds.next p b a with
    | none => rfl
    | some t => exact ih t

theorem exchange (a : Table) (q w : Start) :
    (a.resume 1 10 q).resume 2 14 w = (a.resume 2 14 w).resume 1 10 q := by
  simp only [Tasks.Pool.resume,distinct _ _ _ (show 1 ≠ 2 by decide)]

#print axioms exchange
#print axioms lock
#print axioms next
#print axioms commute
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
