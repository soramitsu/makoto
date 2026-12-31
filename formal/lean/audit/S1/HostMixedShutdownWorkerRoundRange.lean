import HostMixedShutdownWorkerRoundBudgeted
import HostMixedShutdownWindowsQualified

/-! A paired receipt suffices once. At the Echo entry the decoded
    declaration supplies the bound for all further worker allowances.
    The listener may use any slice of at least 19 ticks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
variable {p : Schema.Program} {bs : List UInt8} {slice n : Nat} {b : Raw.Budget}

theorem Publication.budget (ok : Publication.checked p Raw.EchoBudget.worker slice = true)
    (paid : Raw.EchoBudget.fundedWorker p b = true) (wide : 19 ≤ n) :
    Publication.checked p b n = true := by
  obtain ⟨deep,steps⟩ := Raw.EchoBudget.allowance paid
  simp only [Publication.checked,Passage.checked,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok ⊢
  obtain ⟨shallow,minimum,capacity,polling,suffix,production,closing,source,_,_,_,layout,clear⟩ := ok
  exact ⟨shallow,minimum,capacity,polling,suffix,production,closing,source,
    by omega,by omega,by omega,layout,clear⟩

namespace Passage.Frontier.ListenerSteps.Balance
open Mutex.Accept Duration.SharedEntry
open Startup.Offset

theorem budgetService (run : serviceAt bs slice = some p) (extra : frameChecks bs p = true)
    (paid : Raw.EchoBudget.fundedWorker p b = true) (wide : 19 ≤ n) :
    ∀ policy floor, Certified bs p
      (relative (Observation.family (reference p policy floor n b))) := by
  obtain ⟨source,program,valid⟩ := sameCore run
  simp only [supports,Bool.and_eq_true,and_assoc] at valid
  obtain ⟨_,safe,tested,types,_,_,check,_,ok,_,_,_,_,_,_,_,layout,locks⟩ := valid
  exact fun _ _ => scanned source safe program tested types (Publication.budget ok paid wide)
    (Raw.EchoBudget.allowance paid).2 wide
    (Workers.fundedScans layout tested types locks check paid (fundedFrames run extra paid))

open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi

namespace WindowsPair
variable {xf yf : Bytes} {xs ys : List Bytes} {depth budget : Nat}
    {t : Packet} {ids : List Nat} {left right : Ofuda.Header}

theorem allowances (ok : qualify bs xf xs yf ys depth budget slice = some (p,t,ids,left,right)) :
    (ids = [] ∧ ∀ drivers, Certified bs p drivers) ∨
    (ids = [10] ∧ ∃ cost, Raw.EchoBudget.quoteWorker p = some cost ∧
      cost ≤ Raw.EchoBudget.worker.steps ∧ ∀ (worker : Raw.Budget) n,
      4 ≤ worker.depth → max 28 cost ≤ worker.steps → 19 ≤ n →
      ∀ policy floor, Certified bs p
        (relative (Observation.family (reference p policy floor n worker)))) := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,reader,_,extra,rfl,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,tasks⟩ := source reader
  rcases tasks with rfl|⟨rfl,service⟩
  · obtain ⟨_,a,_⟩ := runs reader
    exact .inl ⟨rfl,Ofuda.complete a⟩
  simp only [covers,List.isEmpty_cons,Bool.false_or] at extra
  obtain ⟨_,_,valid⟩ := sameCore service
  simp only [supports,Bool.and_eq_true,and_assoc] at valid
  obtain ⟨_,_,_,_,_,_,_,_,_,paid,_⟩ := valid
  simp only [Raw.EchoBudget.checked,Option.any_eq_true,decide_eq_true_eq] at paid
  obtain ⟨cost,quoted,fits⟩ := paid
  refine .inr ⟨rfl,cost,quoted,fits,?_⟩
  intro worker n deep enough wide
  refine budgetService (b := worker) service extra ?_ wide
  simp only [Raw.EchoBudget.fundedWorker,Option.any_eq_true,decide_eq_true_eq,Bool.and_eq_true]
  exact ⟨⟨deep,by omega⟩,cost,quoted,by omega⟩

#print axioms allowances
end WindowsPair
#print axioms budgetService
end Passage.Frontier.ListenerSteps.Balance
#print axioms Publication.budget
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
