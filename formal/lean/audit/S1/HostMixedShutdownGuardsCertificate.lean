import HostMixedShutdownGuardsFinish
import HostMixedShutdownWorkerForwardGrants

/-! Discharge the worker premise at the actual scanner cursor, using
    guard checks on the decoded call tree and the canonical reserve. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Workers
open Mutex.Accept
open Duration.SharedEntry (Retirement)
variable {i tag n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {q w c : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {r t : Mutex.Table} {d : Raw.Budget} {y : Int}

open Duration.SharedEntry
variable {f g frame sender : Func} {decl : Out} {body : EchoStart.Body}
    {sp : Span} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {loc : Nat → Span} {ops : EchoCounter.Site → Stmt} {x : Int} {z : Mutex.Start}

variable {bs : List UInt8}

open Raw.EchoBudget.Guards (finishes first)

def Guarded (p : Schema.Program) : Prop :=
  ∀ [Meaning] {f g decl body x y z q w},
    Duration.SharedEntry.Prefix p f g decl body Raw.EchoBudget.worker x y z q w →
    ∀ {frame sender sp sites inner}, EchoHandoff.Bridge p g frame sender body sp sites inner →
    ∀ {loc ops}, EchoClose.Bundle p g loc body.code ops → EchoClose.accepts p = true →
    0 < x → (y = 0 ∨ y = 1) → 1 < Raw.EchoBudget.worker.depth → 22 ≤ Raw.EchoBudget.worker.steps →
    0 < (Duration.SharedEntry.reply w x).status →
    ∀ a, Duration.SharedEntry.receive p Raw.EchoBudget.worker q = some (false,Duration.SharedEntry.opened w body x a) →
      EchoHandoff.Opened (EchoStart.initialized x y) a x (EchoStart.bytes 4096) 0 1 (Duration.SharedEntry.reply w x) →
      typed p g a = true →
      finishes p g Raw.EchoBudget.worker first y (Duration.SharedEntry.opened w body x a) = true

theorem Guarded.scans (ok : Raw.EchoBudget.checked p = true) (run : Guarded p) :
    Scans p Raw.EchoBudget.worker := by
  intro m f g decl body x y z q w issued frame sender sp sites inner point loc ops bundle
    close pos waiter deep room positive a hit started safe
  have ready := Raw.EchoBudget.Guards.opened ok issued point a
  exact ready.finished point.worker.receive.worker
    (run issued point bundle close pos waiter deep room positive a hit started safe)

#print axioms Guarded.scans
end Workers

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

theorem guarded (source : echo bs = some p) (safe : Observation.accepts p = true)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : statusTypes p = true) (types : Duration.SharedEntry.Walk.extentTypes p = true)
    (budget : Raw.EchoBudget.checked p = true)
    (ok : Publication.checked p Raw.EchoBudget.worker slice = true)
    (wide : 19 ≤ slice) (run : Workers.Guarded p) :
    Certified bs p (relative (Observation.family
      (reference p pick minimum slice Raw.EchoBudget.worker))) :=
  scanned source safe program tested types ok (by decide) wide (run.scans budget)

#print axioms guarded
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
