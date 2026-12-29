import HostTaskSegmentAnswers

/-! Collect every successor from the issued table. Completed workers
    have no next action and a blocked selection contributes no step.
    A fault is a step, including a failed lock callback. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
open Mutex (Start)
open Mutex.Accept
open Mutex.Accept.Continuous.Signal (Origins)
open Constructor.Entry.Dispatch.Rules.Levels
open Tasks.Selection.Terminal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {m : Mutex.Machine} {r : Mutex.Table}

abbrev Outcome := Tasks.State Start Raw.Full.Value Raw.Full.Fault

def moves (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) (r : Mutex.Table) :=
  Search.turns m (answers p b) r (List.range r.tasks.next)

theorem finiteRows (rows : Rounds.Roster r) : Search.Bounded (.running r : Outcome) := by
  have cursor := rows.cursor
  refine ⟨by omega,?_⟩
  intro i entry hit
  have pos : i ≠ 0 := by
    rintro rfl
    rw [rows.zero] at hit
    contradiction
  have hi : i < r.tasks.next := by
    by_cases lt : i < r.tasks.next
    · exact lt
    rw [rows.empty i (by omega)] at hit
    contradiction
  exact ⟨⟨by omega,hi⟩,trivial⟩

theorem issued (origin : Origins p b m) (rows : Rounds.Roster r) :
    ∃ xs, moves p b m r = some xs ∧ ∀ z, z ∈ xs ↔ Tasks.Step m (.running r) z := by
  obtain ⟨xs,found⟩ := Search.available (supported (r := r) origin) (List.range r.tasks.next)
  exact ⟨xs,found,fun _ => Search.successors (precise origin) (finiteRows rows) found⟩

def clean : Outcome → Bool
  | .fault _ => false
  | _ => true

theorem clean_iff {xs : List Outcome}
    (steps : ∀ z, z ∈ xs ↔ Tasks.Step m (.running r) z) :
    xs.all clean = true ↔ ∀ why, ¬ Tasks.Step m (.running r) (.fault why) := by
  rw [List.all_eq_true]
  constructor
  · intro h why fault
    exact Bool.false_ne_true (h _ ((steps _).mpr fault))
  intro safe z mem
  cases z with
  | fault why => exact False.elim (safe why ((steps _).mp mem))
  | _ => rfl

theorem active_iff {xs : List Outcome}
    (steps : ∀ z, z ∈ xs ↔ Tasks.Step m (.running r) z) :
    (!xs.isEmpty) = true ↔ ∃ z, Tasks.Step m (.running r) z := by
  simp only [← steps]
  cases xs with
  | nil => simp
  | cons z zs => exact ⟨fun _ => ⟨z,.head _⟩,fun _ => rfl⟩

#print axioms finiteRows
#print axioms issued
#print axioms clean_iff
#print axioms active_iff
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
