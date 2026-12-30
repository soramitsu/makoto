import HostMixedShutdownWindowsChecked
import HostMixedShutdownWorkerReady

/-! A successful paired qualification certifies the reference
    service for every policy and floor. Empty task lists also
    certify every other driver. -/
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

def covers (bs : Bytes) (p : Schema.Program) (ids : List Nat) :=
  ids.isEmpty || frameChecks bs p

def qualify (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes)
    (depth budget slice : Nat) : Option (Schema.Program × Packet × List Nat × Ofuda.Header × Ofuda.Header) := do
  let (p,t,ids,x,y) ← read bs xf xs yf ys depth budget slice
  guard (covers bs p ids)
  return (p,t,ids,x,y)

theorem qualified (ok : qualify bs xf xs yf ys depth budget slice = some (p,t,ids,left,right)) :
    left.target = "x86_64-pc-windows-msvc" ∧ right.target = "aarch64-pc-windows-msvc" ∧
    left.entries.map Ofuda.publicEntry = right.entries.map Ofuda.publicEntry ∧
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Raw.Full.Goal.Follows p m) ∧
    ServiceRows.generate p = some t ∧ Generated.AllGoals p t ∧
    (ids = [] ∨ ids = [10]) ∧
    (ids = [] → ∀ drivers, Certified bs p drivers) ∧
    ∀ policy floor, Certified bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,reader,_,extra,rfl,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨one,two,keys,same,model,gen,goals,tasks⟩ := source reader
  obtain ⟨_,a,_⟩ := runs reader
  refine ⟨one,two,keys,same,model,gen,goals,tasks.imp_right And.left,?_,?_⟩
  · intro empty
    rw [empty] at a
    exact Ofuda.complete a
  rcases tasks with rfl|⟨rfl,service⟩
  · exact fun _ _ => Ofuda.complete a _
  simp only [covers,List.isEmpty_cons,Bool.false_or] at extra
  exact fun _ _ => referenceService service extra

#print axioms qualified
end WindowsPair
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
