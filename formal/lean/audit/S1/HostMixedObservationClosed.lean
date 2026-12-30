import HostMixedObservationFrontier
import HostMixedObservationCycle
import HostMixedObservationRoute
import HostMixedObservationInterrupt

/-! Close the observation condition for the actual listener policy.
    It suffices to check granted launches at the reference observation
    with projected tapes. No prior driver for other observations is used. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

variable {s t : Mutex.Table}
open Publication (reader model idle readSetup)

variable {bs : List UInt8}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

theorem closure (safe : Observation.accepts p = true) (a : HostReserve.VC.Input) :
    Observation.Closed (reference p pick minimum slice worker a) := by
  apply Observation.Closed.interrupt
  exact Observation.resumingClosed (a := Both.fromPolicy pick a) (worker := worker)
    (fun _ => Observation.cycle safe) a.budget.depth minimum slice

theorem allObservations (source : echo bs = some p) (safe : Observation.accepts p = true)
    (ok : Publication.checked p worker slice = true)
    (grants : Granted p pick minimum slice worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice worker))) :=
  observations source safe ok (fun a _ _ => closure safe a) grants

#print axioms closure
#print axioms allObservations
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
