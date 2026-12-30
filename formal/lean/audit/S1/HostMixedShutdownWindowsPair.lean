import HostMixedShutdownWorkerService
import HostFlowDynamicOfudaPair

/-! One source and two Windows receipts. A task-free residual
    table closes for every driver. Echo uses the checked service
    and names both remaining continuation obligations. -/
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

def passes (bs : Bytes) (slice : Nat) (ids : List Nat) :=
  ids.isEmpty || (decide (ids = [10]) && (serviceAt bs slice).isSome)

def read (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes)
    (depth budget slice : Nat) : Option (Schema.Program × Packet × List Nat × Ofuda.Header × Ofuda.Header) := do
  let (p,t,ids,x,_) ← Ofuda.verify bs xf xs depth budget
  let (_,_,_,y,_) ← Ofuda.verify bs yf ys depth budget
  guard (Ofuda.paired x y && passes bs slice ids)
  return (p,t,ids,x,y)

theorem runs (ok : read bs xf xs yf ys depth budget slice = some (p,t,ids,left,right)) :
    ∃ ls, Ofuda.verify bs xf xs depth budget = some (p,t,ids,left,ls) ∧
      Ofuda.verify bs yf ys depth budget = some (p,t,ids,right,ls) ∧
      Ofuda.paired left right = true ∧ passes bs slice ids = true := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true] at ok
  obtain ⟨_,_,_,_,ls,a,_,_,_,_,_,b,_,⟨pair,allowed⟩,rfl,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Ofuda.shared pair a b
  exact ⟨_,a,b,pair,allowed⟩

theorem source (ok : read bs xf xs yf ys depth budget slice = some (p,t,ids,left,right)) :
    left.target = "x86_64-pc-windows-msvc" ∧ right.target = "aarch64-pc-windows-msvc" ∧
    left.entries.map Ofuda.publicEntry = right.entries.map Ofuda.publicEntry ∧
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Raw.Full.Goal.Follows p m) ∧
    ServiceRows.generate p = some t ∧ Generated.AllGoals p t ∧
    (ids = [] ∨ (ids = [10] ∧ serviceAt bs slice = some p)) := by
  obtain ⟨ls,a,b,pair,allowed⟩ := runs ok
  obtain ⟨one,two,_,_,keys⟩ := Ofuda.pairFacts pair
  obtain ⟨_,unique,_,gen,_,_,_,_,model,claims,_⟩ := Ofuda.source a
  refine ⟨one,two,keys,unique,model,gen,claims,?_⟩
  simp only [passes,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at allowed
  rcases allowed with none|⟨only,other,run⟩
  · exact .inl none
  have decoded := (Coverage.Transcript.checked (sameCore run).1).1
  have eq := (unique other).mp ((Raw.uniqueAt decoded other).mpr rfl)
  exact .inr ⟨only,eq ▸ run⟩

#print axioms runs
#print axioms source
end WindowsPair
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
