import HostMixedShutdownWindowsQualified

/-! The source implication uses no witness bytes or observer.
    The paired reader supplies its hypotheses on both targets. -/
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

def inspect (bs : Bytes) (depth budget slice : Nat) : Option (Schema.Program × Packet × List Nat) := do
  let (p,t,ids) ← Generated.Automatic.check bs depth budget
  guard (passes bs slice ids && covers bs p ids)
  return (p,t,ids)

theorem inspected : inspect bs depth budget slice = some (p,t,ids) ↔
    Generated.Automatic.check bs depth budget = some (p,t,ids) ∧
    passes bs slice ids = true ∧ covers bs p ids = true := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,_,ok,_,both,rfl,rfl,rfl⟩
    exact ⟨ok,both⟩
  exact fun ⟨ok,both⟩ => ⟨_,_,_,ok,(),both,rfl,rfl,rfl⟩

theorem correct (ok : inspect bs depth budget slice = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ServiceRows.generate p = some t ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧
    (Generated.AllGoals p t → ∀ policy floor, Certified bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker)))) := by
  obtain ⟨check,allowed,extra⟩ := inspected.mp ok
  obtain ⟨same,gen,model,_⟩ := Generated.Automatic.source check
  refine ⟨same,gen,model,?_⟩
  intro goals policy floor
  simp only [passes,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at allowed
  rcases allowed with rfl|⟨rfl,other,run⟩
  · exact Generated.Automatic.correct check goals _
  have decoded := (Coverage.Transcript.checked (sameCore run).1).1
  have eq := (same other).mp ((Raw.uniqueAt decoded other).mpr rfl)
  simp only [covers,List.isEmpty_cons,Bool.false_or] at extra
  exact referenceService (eq ▸ run) extra

theorem fromPair (ok : qualify bs xf xs yf ys depth budget slice = some (p,t,ids,left,right)) :
    inspect bs depth budget slice = some (p,t,ids) ∧ Generated.AllGoals p t := by
  obtain ⟨_,_,_,_,_,_,goals,_⟩ := qualified ok
  refine ⟨inspected.mpr ?_,goals⟩
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,reader,_,extra,rfl,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨_,a,_,_,allowed⟩ := runs reader
  exact ⟨(Generated.Automatic.rechecked.mp (Ofuda.verified.mp a).2.2.2).1,allowed,extra⟩

#print axioms inspected
#print axioms correct
#print axioms fromPair
end WindowsPair
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
