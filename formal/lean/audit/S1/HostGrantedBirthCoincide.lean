import HostGrantedBirthInitial
import HostTypedSharedSole

/-! Before the worker fork, scheduler steps map to the unique
    rows of the original publication chain. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex.Accept.Continuous
open Mutex.Accept
open Passage.Frontier.ListenerSteps
open Publication (reader readSetup)
variable {p : Schema.Program} {level minimum slice : Nat} {worker : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service req : HostBox.Request emptyObs}
    {r : Sample emptyObs} {x : Second emptyObs} {q : Decision.Plan} {addr : Int}
    {y : Trial emptyObs} {job : Constructor.Request} {bs : List UInt8}

namespace Passage.Frontier.ListenerSteps.Balance.Handles

open Tasks.Transport

theorem coincide {d : Mutex.Machine} {s u t : Mutex.Table} {n : Nat} {h : SharedHeap.State}
    (align : Agrees (Observation.node emptyObs) m
      (Interrupt.driver p level minimum slice worker d))
    (law : Signal.Origins p worker d)
    (path : Projected.Grant.Family.Segment m o n s h t)
    (actual : Publication.Chain p worker d (pool (Observation.node emptyObs) s) n u) :
    pool (Observation.node emptyObs) t = u := by
  induction path generalizing u with
  | done => cases actual; rfl
  | @move n s r t h k _ forced _ _ ih =>
    cases actual with
    | @more _ target _ _ head tail =>
      obtain ⟨a,one,away,moves⟩ := head
      have run := Projected.Grant.Family.single forced.1
      have step : Tasks.Step (Interrupt.driver p level minimum slice worker d)
          (.running (pool (Observation.node emptyObs) s))
          (.running (pool (Observation.node emptyObs) r)) :=
        (Tasks.Transport.steps (src := .running s) align).mpr ⟨_,run,rfl⟩
      have same := SharedFrames.chosen law moves (SharedFrames.unparked one away step)
      rw [← same] at tail
      exact ih tail

#print axioms coincide
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
