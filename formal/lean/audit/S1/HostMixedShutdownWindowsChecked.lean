import HostMixedShutdownWindowsPair

/-! The direct Windows result keeps both files and the exact
    ordered residual table. Entries without tasks need no
    scheduler assumption, including no choice of policy. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6400000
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

open Duration.SharedEntry.Walk.Scan.Decision (locals acceptsRecord)

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi

namespace WindowsPair
variable {xf yf : Bytes} {xs ys : List Bytes} {depth budget : Nat}
    {t : Packet} {ids : List Nat} {left right : Ofuda.Header}

theorem checked (ok : read bs xf xs yf ys depth budget slice = some (p,t,ids,left,right)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Raw.Full.Goal.Follows p m) ∧
    ServiceRows.generate p = some t ∧ Generated.AllGoals p t ∧
    ((ids = [] ∧ ∀ drivers, Certified bs p drivers) ∨
     (ids = [10] ∧ serviceAt bs slice = some p ∧
      (Raw.EchoBudget.Guards.MoreRounds p Raw.EchoBudget.worker →
       Raw.EchoBudget.Guards.Writebacks p Raw.EchoBudget.worker →
       ∀ policy floor, Certified bs p
         (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker)))))) := by
  obtain ⟨_,_,_,unique,model,gen,goals,tasks⟩ := source ok
  refine ⟨unique,model,gen,goals,?_⟩
  rcases tasks with rfl|⟨only,service⟩
  · obtain ⟨_,a,_⟩ := runs ok
    exact .inl ⟨rfl,Ofuda.complete a⟩
  exact .inr ⟨only,service,fun rounds writes _ _ => sourceService service rounds writes⟩

#print axioms checked
end WindowsPair
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
