import HostMixedObservationWorkerPath

/-! Check all continuations, not just a particular cell payload
    or one reachable callback return. A refusal or a retired task
    has no new tape to check. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex (Start)
open Mutex.Accept
variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {q w : Start} {o : Heap.Oracle}

theorem workerLock (h : Stable q) (p : Schema.Program) (b : Raw.Budget) (n : Nat) :
    Kept (Continuous.dispatch p b n q) := by
  unfold Continuous.dispatch
  cases found : Continuous.inspect p b n q with
  | none => rfl
  | some d =>
    obtain ⟨_,_,path⟩ := (Continuous.reached found).path
    have kept : Stable d.node := h.workerPath path
    have fixed : node emptyObs ∘ (Continuous.call p b d).resume =
        (Continuous.call p b d).resume := by
      funext v
      exact (show Stable ((Continuous.call p b d).resume v) from kept.same rfl).fixed
    unfold Kept
    rw [Tasks.Transport.action,fixed]

theorem workerAdd {d : Continuous.Counter} (h : Stable q)
    (ok : Continuous.counter p b n q = some d) :
    Kept (.atomic 2 3 (EchoCounter.op .service d.k)) := by
  obtain ⟨_,_,_,_,_,_,_,_,path,_⟩ := Continuous.located ok
  have kept : Stable d.before := h.workerPath path
  have fixed (i : Nat) : node emptyObs ∘ d.k i = d.k i := by
    funext v
    exact (show Stable (d.k i v) from kept.same rfl).fixed
  simp only [Kept,Tasks.Transport.action,EchoCounter.op]
  split <;> rw [Tasks.Transport.atomic,fixed]

theorem workerRound (h : Stable q) (p : Schema.Program) (b : Raw.Budget) :
    Kept (Continuous.Rounds.action p b q) := by
  unfold Continuous.Rounds.action
  split
  · exact workerLock h p b _
  · split
    · exact workerAdd h (by assumption)
    · rfl
  · split <;> rfl
  · rfl

#print axioms workerLock
#print axioms workerAdd
#print axioms workerRound
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
