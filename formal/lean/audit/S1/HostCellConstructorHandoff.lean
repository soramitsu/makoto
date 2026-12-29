import HostCellConstructorRun
import HostCellChoicesProgram

/-! Replace the six setup actions by the checked constructor driver.
    Later scheduler choices and task tables are unchanged. A schedule
    continuing past the handoff necessarily saw both grants. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Echo
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open Mutex (Start Chain Table)
open Mutex.Accept
open Mutex.Accept.Choices (Forced Chosen Solo Service State)

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle}
    {m : Mutex.Machine} {r a : Table} {n : Nat}

theorem witness (proof : Forced m r n (.running a)) :
    ∃ (path : Nat → Table) (ids : Nat → Nat), path 0 = r ∧ path n = a ∧
      ∀ i, i < n → Chosen m (path i) (ids i) (.running (path (i+1))) := by
  generalize eq : (Tasks.State.running a : State) = out at proof
  induction proof generalizing a with
  | start =>
    cases eq
    exact ⟨fun _ => r,fun _ => 1,rfl,rfl,by intro i h; omega⟩
  | @step k t out prior move ih =>
    cases eq
    obtain ⟨path,ids,zero,last,step⟩ := ih rfl
    have endStep := (move _).mpr rfl
    cases endStep with
    | @schedule _ i _ _ _ live fire =>
      refine ⟨fun j => if j = k+1 then a else path j,
        fun j => if j = k then i else ids j,by simpa using zero,by simp,?_⟩
      intro j lt
      by_cases hit : j = k
      · subst j
        simp only [if_neg (show k ≠ k+1 by omega),ite_true,last]
        exact ⟨_,_,live,fire⟩
      · simp only [if_neg hit,if_neg (show j ≠ k+1 by omega),
          if_neg (show j+1 ≠ k+1 by omega)]
        exact step j (by omega)

#print axioms witness

def stage (p : Schema.Program) (o : Heap.Oracle) (service : Service) (i : Nat) : Mutex.Machine :=
  let driver := Choices.machine p o service
  if i < 6 then run p o driver else driver

theorem splice (h : Mutex.Ready p s) (ok : check p s = true)
    {service : Service} {path : Nat → Table} {ids : Nat → Nat}
    (initial : path 0 = s.firstPool)
    (moves : ∀ i, i < 11 → Chosen (stage p o service i) (path i) (ids i) (.running (path (i+1)))) :
    ∃ (frames : Nat → Table) (selected : Nat → Nat),
      frames 0 = s.firstPool ∧
      (∀ i, i < 11 → Chosen (Choices.machine p o service) (frames i)
        (selected i) (.running (frames (i+1)))) ∧
      ∀ i, 6 ≤ i → frames i = path i ∧ selected i = ids i := by
  have all := forced h ok o (Choices.machine p o service)
  let states := fun i => (Tasks.State.running (path i) : State)
  have start : states 0 = .running s.firstPool := by rw [← initial]
  have agree := all.agrees states start (fun i bound => by
    have lt : i < 6 := by split at bound <;> omega
    have step := moves i (by omega)
    simp only [stage,if_pos lt] at step
    obtain ⟨_,_,active,fire⟩ := step
    exact .schedule active fire)
  unfold Mutex.terminal at agree
  by_cases pass : (o 0 && o 1) = true
  · rw [if_pos pass] at agree
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp pass
    rw [if_pos one] at agree
    have atSix : path 6 = s.finished o := Tasks.State.running.inj agree
    obtain ⟨before,_⟩ := Choices.grantedSetup (service := service) h one two
    obtain ⟨frames,chosen,first,last,old⟩ := witness before
    refine ⟨fun j => if j < 6 then frames j else path j,
      fun j => if j < 6 then chosen j else ids j,by simpa using first,?_,?_⟩
    · intro i lt
      by_cases early : i < 6
      · simp only [if_pos early]
        split
        · exact old i early
        · have eq : i+1 = 6 := by omega
          have row := old i early
          rw [eq,last] at row
          rw [eq,atSix]
          exact row
      · simpa only [stage,if_neg early,if_neg (show ¬i+1 < 6 by omega)] using moves i lt
    · intro i late
      simp only [if_neg (Nat.not_lt.mpr late),and_self]
  · rw [if_neg pass] at agree
    contradiction

#print axioms splice
end Echo
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
