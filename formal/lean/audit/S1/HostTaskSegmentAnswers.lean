import HostTaskSegmentChoice
import TaskSelectionTotal

/-! Recompute the sole observable callback result against the current
    referent. Preserve failures as scheduler outcomes. Host choices
    are already consumed inside a driver with these origins. -/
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

def answers (p : Schema.Program) (b : Raw.Budget) :
    Search.Answers Start Raw.Full.Value Raw.Full.Fault where
  compare := some inferInstance
  host _ := none
  lock q old := do
    let .lock n ← Continuous.locate p b q | none
    let d ← Continuous.inspect p b n q
    return [Continuous.pay p (Nested.After.PostCount.allowance b d.node) d.request old]

theorem precise (origin : Origins p b m) : Search.Exact m (answers p b) := by
  constructor
  · intros; contradiction
  intro q j tag call old xs issued found result
  have h := origin q
  rw [issued] at h
  obtain ⟨n,d,inspected,rfl,rfl,rfl,plan⟩ := h
  simp only [answers,plan,inspected,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at found
  subst xs
  rw [List.mem_singleton]
  constructor
  · intro same
    exact ⟨fun _ => false,same.symm⟩
  rintro ⟨_,same⟩
  exact Eq.symm same

theorem supported (origin : Origins p b m) : Search.Supports m (answers p b) r := by
  intro i tag q _
  have h := origin q
  generalize m.dispatch q = act at h ⊢
  cases act <;> try exact ⟨_,rfl⟩
  case host => contradiction
  obtain ⟨n,d,inspected,rfl,rfl,rfl,plan⟩ := h
  rw [Search.alternatives]
  split
  · exact ⟨_,rfl⟩
  simp [answers,plan,inspected]

#print axioms precise
#print axioms supported
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
