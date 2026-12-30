import HostFlowDynamicSharedExecution

/-! From the independent generated logical claims to every original
    postcondition, for every input satisfying the original requirements.
    Model existence is checked separately from universal validity. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Discharged Binding QuestionText Ukehi

def declarations (p : Schema.Program) (a : Interface) :=
  (p.fns.any fun f => f.body.isSome) && p.fns.zipIdx.all fun (g,i) =>
    g.body.isSome || (decide (Calls.opOf g = some .SharedTryNew) &&
      SharedHeap.linkedOp p a i .SharedTryNew)

def check (bs : List UInt8) (a : Interface) (depth budget : Nat) :
    Option (Schema.Program × Audit) := do
  let p ← Raw.decodeAll bs
  guard (declarations p a)
  let t ← generate p a
  guard (Generated.Automatic.localChecks p t.logical depth budget)
  return (p,t)

variable {bs : List UInt8} {p : Schema.Program} {a : Interface} {t : Audit}
    {depth budget : Nat}

theorem accepted (ok : check bs a depth budget = some (p,t)) :
    decodeAll bs = some p ∧ declarations p a = true ∧ generate p a = some t ∧
    (∃ m, Goal.Follows p m) := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Generated.Automatic.localChecks,
    Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨_,read,_,decl,_,generated,_,⟨model,_⟩,rfl,rfl⟩ := ok
  refine ⟨read,decl,generated,?_⟩
  rcases model with plain|ranked
  · exact Laws.existsMeaning plain
  exact (Ranked.Phase.Synthesis.meaning ranked).1

def Covered [Meaning] (bs : List UInt8) (p : Schema.Program) (a : Interface) (t : Audit) :=
  HostReserve.VC.Package.TranscriptDeclarations p ∧
  ∀ i f code, p.fns[i]? = some f → f.body = some code →
    ∃ u n gs, (i,gs) ∈ t.logical.functions ∧ gs.length = 2 * f.ensures.length ∧
      Export.scan p f a (Export.start f) code = some (u,n) ∧ questions p a f u = some gs ∧
      ∀ q : HostReserve.VC.Input, q.fid = i → Static.Admissible p f q.args →
        Requires p f q.args → ∀ o, Proven bs p f a q o code u n

theorem fromBytes (ok : check bs a depth budget = some (p,t)) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧ generate p a = some t ∧
    Discharged.extra t.logical = [] ∧ (∃ m, Goal.Follows p m) ∧
    (Generated.AllGoals p t.logical → ∀ m, Goal.Follows p m → @Covered m bs p a t) := by
  obtain ⟨read,_,gen,model⟩ := accepted ok
  refine ⟨Raw.uniqueAt read,gen,(kept gen).1,model,?_⟩
  intro valid m equations
  letI : Meaning := m
  obtain ⟨decls,goals⟩ := sufficient gen (valid m equations)
  refine ⟨decls,?_⟩
  intro i f code slot fn
  obtain ⟨h,u,n,gs,inside,scan,given⟩ := selected (generated gen).1 slot fn
  refine ⟨u,n,gs,inside,size given,scan,given,?_⟩
  intro q same typed pre
  exact proven read (same.symm ▸ slot) fn h scan given (goals _ inside) typed pre

def verify (bs : List UInt8) (a : Interface) (depth budget : Nat) :
    Option (Schema.Program × Audit) := do
  let (p,t) ← check bs a depth budget
  guard ((Discharged.published t.logical).all HeapAudit.discharge)
  return (p,t)

theorem verified (ok : verify bs a depth budget = some (p,t)) :
    check bs a depth budget = some (p,t) ∧ Generated.AllGoals p t.logical ∧
      ∀ m, Goal.Follows p m → @Covered m bs p a t := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,List.all_eq_true] at ok
  obtain ⟨p,t,pass,_,proof,rfl,rfl⟩ := ok
  have valid : Generated.AllGoals p t.logical := by
    intro m _ g mem
    letI : Meaning := m
    cases g with
    | obligation g => exact Receipts.Agreement.valid (proof _ mem)
    | «example» x =>
      intro ρ
      exact Receipts.Agreement.valid (p := p) (g := ⟨none,.assertion,[],[],x⟩)
        (proof _ mem) ρ (by simp) (by simp)
  exact ⟨pass,valid,(fromBytes pass).2.2.2.2 valid⟩

#print axioms fromBytes
#print axioms verified
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
