import HostMixedShutdownWorkerForwardScans
import HostMixedShutdownPassageBalanceChecked

/-! It suffices to establish the worker route on post-receive scanners.
    The real listener supplies the socket, tape, waiter and activation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

variable {x : Second emptyObs} {q : Decision.Plan}
local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {pick : Profiles.Policy}

open Duration.SharedEntry (statusTypes)

theorem scanPaths [Meaning] (program : Duration.SharedEntry.inspect bs = some p)
    (tested : statusTypes p = true) (types : Duration.SharedEntry.Walk.extentTypes p = true)
    (room : 22 ≤ worker.steps) (scan : Workers.Scans p worker) :
    CheckedPaths p level minimum slice worker system j := by
  intro ks u added replayed now k t went cap total v body l f fd status offer live child start born yes
  have src := offer.src
  have pending := offer.fork
  obtain ⟨_,layout⟩ := src.shape
  obtain ⟨_,_,ops⟩ := src.operations
  have wide := src.wide
  obtain ⟨granted,hit,back⟩ := pending.returnsAt layout src.loop ops src.supported src.close
    offer.spare offer.late src.space (by omega : 5 ≤ slice) level minimum
    (Clock.renew p service minimum slice worker) caller o
  have num : waiter cap = 0 ∨ waiter cap = 1 := by
    unfold waiter
    split <;> simp
  cases start.symm.trans back.launch
  exact scan.workerPath program tested types (Listener.Configured.sent hit) pending.socket
    pending.live.parent pending.positive pending.signed num src.space.2 room yes

theorem scanGrants (source : echo bs = some p)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : statusTypes p = true) (types : Duration.SharedEntry.Walk.extentTypes p = true)
    (room : 22 ≤ worker.steps) (scan : Workers.Scans p worker) :
    CheckedGrants p pick minimum slice worker := by
  obtain ⟨_,seen,_⟩ := Transcript.checked source
  obtain ⟨_,_,_,⟨meaning,_⟩,_⟩ := HostReserve.VC.Package.Echo.inspected seen
  letI : Meaning := meaning
  intro a awake zero rs stable o v hit
  dsimp only
  intro yes z slot
  exact scanPaths program tested types room scan

theorem scanned (source : echo bs = some p) (safe : Observation.accepts p = true)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : statusTypes p = true) (types : Duration.SharedEntry.Walk.extentTypes p = true)
    (ok : Publication.checked p worker slice = true)
    (room : 28 ≤ worker.steps) (wide : 19 ≤ slice)
    (scan : Workers.Scans p worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice worker))) :=
  CheckedGrants.certified source safe program tested ok room wide
    (scanGrants source program tested types (by omega) scan)

#print axioms scanPaths
#print axioms scanGrants
#print axioms scanned
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
