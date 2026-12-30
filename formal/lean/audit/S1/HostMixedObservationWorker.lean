import HostMixedObservationWorkerRound
import HostCellRelaySocketMachine

/-! The worker route checks the closure call when the clock is
    zero. All subsequent turns use the continuous prefix runner. -/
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

theorem workerChild (ok : Child.enter p b q = some w) :
    w.data.host.tape = q.data.host.tape := by
  unfold Child.enter at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rfl

theorem workerEnter (ok : Relay.Entry.Socket.enter p q = some w) :
    w.data.host.tape = q.data.host.tape := by
  unfold Relay.Entry.Socket.enter at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,ran,_,_,rfl⟩ := ok
  exact workerChild ran

theorem worker (h : Stable q) (active : (q.aux 1).isSome = true) :
    Kept (Relay.Entry.Socket.action p o b q) := by
  rw [Relay.Entry.Socket.action,if_pos active]
  split
  · split
    next ok => exact (h.same (workerEnter ok)).next
    rfl
  exact workerRound h p b

#print axioms workerChild
#print axioms workerEnter
#print axioms worker
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
