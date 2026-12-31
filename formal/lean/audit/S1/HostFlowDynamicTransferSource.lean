import HostFlowDynamicTransferProof

/-! The byte check admits packages containing both producers and
    consumers. Source obligations are independent of execution and are
    required for all models. No production receipt IDs are assigned. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Discharged Binding QuestionText Ukehi

def declarations (p : Schema.Program) (a : Interface) :=
  (p.fns.any fun f => f.body.isSome && decide (f.ret = .Unit)) &&
  p.fns.zipIdx.all fun (g,i) =>
    g.body.isSome ||
    (decide (Calls.opOf g = some .SharedTryNew) && SharedHeap.linkedOp p a i .SharedTryNew) ||
    (decide (Calls.opOf g = some .SharedClone) && SharedHeap.linkedOp p a i .SharedClone)

def check (bs : List UInt8) (a : Interface) (depth budget : Nat) :
    Option (Schema.Program × Packet) := do
  let p ← Raw.decodeAll bs
  guard (declarations p a)
  let t ← generate p a
  guard (Generated.Automatic.localChecks p t depth budget)
  return (p,t)

variable {bs : List UInt8} {p : Schema.Program} {a : Interface} {t : Packet}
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

def Correct [Meaning] (bs : List UInt8) (p : Schema.Program) (a : Interface) (t : Packet) :=
  HostReserve.VC.Package.TranscriptDeclarations p ∧
  ∀ i f code, p.fns[i]? = some f → f.body = some code →
    (Export.Header p f a ∧ ∃ u n gs, (i,gs) ∈ t.functions ∧ gs.length = 2 * f.ensures.length ∧
      Export.scan p f a (Export.start f) code = some (u,n) ∧
      SharedAudit.questions p a f u = some gs ∧
      ∀ q : HostReserve.VC.Input, q.fid = i → Static.Admissible p f q.args →
        Requires p f q.args → ∀ o, SharedAudit.Proven bs p f a q o code u n) ∨
    (∃ j ds gs, Consume.Checked p a f j ∧ (i,ds ++ gs) ∈ t.functions ∧
      ds.length = j.fn.requires.length ∧ demands p f j = some ds ∧
      HeapAudit.questions p f = some gs ∧
      ∀ q : HostReserve.VC.Input, q.fid = i → Static.Admissible p f q.args →
        Requires p f q.args → ∀ o, Proven bs p a f j q o)

theorem fromBytes (ok : check bs a depth budget = some (p,t)) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧ generate p a = some t ∧
    Discharged.extra t = [] ∧ (∃ m, Goal.Follows p m) ∧
    (Generated.AllGoals p t → ∀ m, Goal.Follows p m → @Correct m bs p a t) := by
  obtain ⟨read,_,gen,model⟩ := accepted ok
  refine ⟨Raw.uniqueAt read,gen,kept gen,model,?_⟩
  intro valid m equations
  letI : Meaning := m
  obtain ⟨decls,goals⟩ := sufficient gen (valid m equations)
  refine ⟨decls,?_⟩
  intro i f code slot fn
  rcases selected gen slot fn with ⟨h,u,n,gs,inside,scan,given⟩|⟨j,ds,gs,call,ask,post,row⟩
  · refine .inl ⟨h,u,n,gs,inside,SharedAudit.size given,scan,given,?_⟩
    intro q same typed pre
    exact SharedAudit.proven read (same.symm ▸ slot) fn h scan given (goals _ inside) typed pre
  · refine .inr ⟨j,ds,gs,call,row,size ask,ask,post,?_⟩
    intro q same typed pre
    exact proven read gen goals (same.symm ▸ slot) call ask post (same.symm ▸ row) typed pre

/-- Select a consuming body by its original declaration. The job,
    required row, dynamic reply and termination bounds are derived. -/
theorem atCall [Meaning] {q : HostReserve.VC.Input} {f : Func} {code : Block}
    (covered : Correct bs p a t) (idx : p.fns[q.fid]? = some f)
    (fn : f.body = some code) (ret : f.ret = .Unit) (typed : Static.Admissible p f q.args)
    (pre : Requires p f q.args) :
    ∃ j, Consume.Checked p a f j ∧ ∀ o, Proven bs p a f j q o := by
  rcases covered.2 _ _ _ idx fn with ⟨h,_⟩|⟨j,_,_,call,_,_,_,_,run⟩
  · cases ret.symm.trans h.ret
  exact ⟨j,call,run q rfl typed pre⟩

def verify (bs : List UInt8) (a : Interface) (depth budget : Nat) :
    Option (Schema.Program × Packet) := do
  let (p,t) ← check bs a depth budget
  guard ((Discharged.published t).all HeapAudit.discharge)
  return (p,t)

theorem verified (ok : verify bs a depth budget = some (p,t)) :
    check bs a depth budget = some (p,t) ∧ Generated.AllGoals p t ∧
      ∀ m, Goal.Follows p m → @Correct m bs p a t := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,List.all_eq_true] at ok
  obtain ⟨p,t,pass,_,proof,rfl,rfl⟩ := ok
  have valid : Generated.AllGoals p t := by
    intro m _ g mem
    letI : Meaning := m
    cases g with
    | obligation g => exact Receipts.Agreement.valid (proof _ mem)
    | «example» x =>
      intro ρ
      exact Receipts.Agreement.valid (p := p) (g := ⟨none,.assertion,[],[],x⟩)
        (proof _ mem) ρ (by simp) (by simp)
  exact ⟨pass,valid,(fromBytes pass).2.2.2.2 valid⟩

#print axioms accepted
#print axioms fromBytes
#print axioms atCall
#print axioms verified
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
