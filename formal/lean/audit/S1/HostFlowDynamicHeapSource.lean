import HostFlowDynamicHeapTable
import HostMixedReceiptConsequence

/-! Source correctness for every decoded program in the checked fragment.
    Reuse the all-claims judgment but never attach these additional audit
    obligations to a production witness list. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.HeapAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.StaticBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Discharged Binding QuestionText Ukehi

def check (bs : List UInt8) (depth budget : Nat) : Option (Schema.Program × Audit) := do
  let p ← Raw.decodeAll bs
  guard (HostReserve.Bridge.declarations p && GateRaw.Drive.bodyless p)
  let a ← generate p depth
  guard (Generated.Automatic.localChecks p a.logical depth budget)
  return (p,a)

variable {p : Schema.Program} {a : Audit} {depth budget : Nat} {bs : List UInt8}

theorem accepted (ok : check bs depth budget = some (p,a)) :
    Raw.decodeAll bs = some p ∧ HostReserve.Bridge.declarations p = true ∧
    GateRaw.Drive.bodyless p = true ∧ generate p depth = some a ∧
    (∃ m, Raw.Full.Goal.Follows p m) := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Generated.Automatic.localChecks,
    Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨_,read,_,⟨decl,hosts⟩,_,generated,_,⟨model,_⟩,rfl,rfl⟩ := ok
  refine ⟨read,decl,hosts,generated,?_⟩
  rcases model with plain|ranked
  · exact Laws.existsMeaning plain
  exact (Ranked.Phase.Synthesis.meaning ranked).1

theorem correct (ok : check bs depth budget = some (p,a)) (goals : AllGoals p a)
    (drivers : Coverage.Drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨read,decl,hosts,gen,model⟩ := accepted ok
  have duties : Coverage.Transcript.Obligations p drivers := by
    refine ⟨model,?_⟩
    intro m eqs
    letI : Meaning := m
    obtain ⟨contracts,program⟩ := sufficient gen (goals m eqs)
    exact ⟨contracts,fun next =>
      Coverage.liftTable (Across.goals read decl hosts program next)⟩
  exact ⟨duties,Coverage.Transcript.correct read duties⟩

theorem source (ok : check bs depth budget = some (p,a)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ generate p depth = some a ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧
    (Generated.AllGoals p a.logical → ∀ drivers, Coverage.Transcript.Certified bs p drivers) := by
  obtain ⟨read,_,_,gen,model⟩ := accepted ok
  exact ⟨Raw.uniqueAt read,gen,model,fun goals drivers =>
    (correct ok ((sameGoals gen).mp goals) drivers).2⟩

def discharge : Claim → Bool
  | .obligation g => Receipts.Agreement.prove g
  | .example t => Receipts.Agreement.prove ⟨none,.assertion,[],[],t⟩

def verify (bs : List UInt8) (depth budget : Nat) : Option (Schema.Program × Audit) := do
  let (p,a) ← check bs depth budget
  guard (a.claims.all discharge)
  return (p,a)

theorem verified (ok : verify bs depth budget = some (p,a)) :
    check bs depth budget = some (p,a) ∧ AllGoals p a ∧
    ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,List.all_eq_true] at ok
  obtain ⟨p,a,pass,_,proof,rfl,rfl⟩ := ok
  have goals : AllGoals p a := by
    intro m _ g mem
    letI : Meaning := m
    cases g with
    | obligation g => exact Receipts.Agreement.valid (proof _ mem)
    | «example» t =>
      intro ρ
      exact Receipts.Agreement.valid (p := p) (g := ⟨none,.assertion,[],[],t⟩)
        (proof _ mem) ρ (by simp) (by simp)
  exact ⟨pass,goals,fun drivers => (correct pass goals drivers).2⟩

#print axioms accepted
#print axioms correct
#print axioms source
#print axioms verified
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.HeapAudit
