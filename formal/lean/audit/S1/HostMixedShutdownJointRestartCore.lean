import HostFlowDynamicZero
import HostMixedShutdownJointRestartSource

/-! Route the final listener entry directly from the generated
    goals or the witness bytes to cooperative restart safety. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt.Restart
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

variable {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int}
    {cap total phase : Nat} {a d g : Signal.Joint}
open Drain (Watch Settled)
open PoolCounter (Valid)

open Dynamic.Declared.Split.Plan.Generated (zeroBased rechecked)

theorem sourceDuties (ok : Dynamic.Declared.Split.Plan.Generated.check bs = some (p,packet,[10]))
    (goals : Dynamic.Declared.Split.Plan.Generated.AllGoals p packet)
    (shape : entryShape p = true) (start : Startup.check p = true) (wide : 4 ≤ extra+1)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (done : Duties bs p pick minimum extra worker prior) :
    Certified bs p (relative (policy pick p minimum extra worker prior)) := by
  exact (zeroBased ok goals shape start).mp
    (allCallers (Dynamic.Declared.Split.Plan.Generated.accepted.mp ok).1 wide code entry done)

theorem witnessDuties
    (yes : Dynamic.Declared.Split.Plan.Generated.replay bs profile bytes rows = some (p,packet,[10]))
    (shape : entryShape p = true) (start : Startup.check p = true) (wide : 4 ≤ extra+1)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (done : Duties bs p pick minimum extra worker prior) :
    Certified bs p (relative (policy pick p minimum extra worker prior)) :=
  sourceDuties (rechecked yes).1 (Dynamic.Declared.Split.Plan.Generated.independent yes).2.2.2.1 shape start wide code entry done

#print axioms sourceDuties
#print axioms witnessDuties
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
