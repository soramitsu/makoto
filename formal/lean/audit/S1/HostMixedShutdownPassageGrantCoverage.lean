import HostMixedObservationClosed
import HostMixedShutdownPassageGrantSource

/-! Transfer the grant obligations to all observations. A slice
    of at least nineteen pays for the first uncapped park. -/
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

namespace ListenerSteps

def Admitted (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (worker : Raw.Budget) :=
  ∀ a, Awake a → a.next = 0 → ∀ rs : Machine.Tape emptyObs,
    Observation.tape emptyObs rs = rs → ∀ o v, Dispatch.start p (actual a o rs) = .handoff v →
    let req := actual a o rs
    let service := Both.fromPolicy pick a
    Publication.granted req service v = true →
    ∀ z, readSetup p req v = some z →
    let j := idle (Counter.launch v z.job z.body)
    let m := model p req service req.budget.depth minimum slice worker
    Workers.Grants p req.budget.depth minimum slice worker m j ∧
    Accounting p req.budget.depth minimum slice worker m j

theorem granted (source : echo bs = some p) (ok : Publication.checked p worker slice = true)
    (wide : 19 ≤ slice) (accepted : Admitted p pick minimum slice worker) :
    Granted p pick minimum slice worker := by
  intro a awake zero rs stable o v hit
  apply test (req := actual a o rs) (service := Both.fromPolicy pick a) source ok awake.1 awake.2.1 awake.2.2.1 rfl hit
  intro yes z slots
  refine ⟨?_,accepted a awake zero rs stable o v hit yes z slots⟩
  intro _
  omega

theorem certified (source : echo bs = some p) (safe : Observation.accepts p = true)
    (ok : Publication.checked p worker slice = true)
    (wide : 19 ≤ slice) (accepted : Admitted p pick minimum slice worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice worker))) :=
  allObservations source safe ok (granted source ok wide accepted)

#print axioms granted
#print axioms certified
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
