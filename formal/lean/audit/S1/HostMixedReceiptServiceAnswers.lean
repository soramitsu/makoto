import HostMixedReceiptServices

/-! Relate answers by identifier to generated service duties without
    a receipt, prior release theorem or execution guard. The rules-two
    table has no hidden lemma applications. On each present body where
    the host generator succeeds, its exact obligations are justified. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.ServiceAnswers
open NativeProof EvidenceReplay

def inspect (bs observer : Bytes) :
    Option (Document × Schema.Program × Packet × List Ukehi.Line) := do
  let (d,p,t,ls) ← audit bs observer
  guard (d.rules == 2)
  return (d,p,t,ls)

variable {bs observer base : Bytes} {profile : String} {rows : List Bytes}
    {d : Document} {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}

theorem inspected : inspect bs observer = some (d,p,t,ls) ↔
    audit bs observer = some (d,p,t,ls) ∧ version d = .two := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,Static.guarded,beq_iff_eq]
  constructor
  · rintro ⟨_,_,_,_,read,_,two,rfl,rfl,rfl,rfl⟩
    exact ⟨read,by simp [version,two]⟩
  rintro ⟨read,two⟩
  refine ⟨_,_,_,_,read,(),?_,rfl,rfl,rfl,rfl⟩
  unfold version at two
  split at two <;> first | assumption | contradiction

variable (ok : inspect bs observer = some (d,p,t,ls))
include ok

theorem publicOnly [Meaning] :
    (∀ other, Raw.Represents bs other ↔ other = p) ∧
    (∀ other, Represents observer other ↔ other = d) ∧
    generate p = some t ∧ extra t = [] ∧
    (Ordered p t ↔ Binding.Answers p d.inventory ls) := by
  obtain ⟨read,two⟩ := inspected.mp ok
  obtain ⟨doc,core,printed⟩ := audited read
  exact ⟨core,doc,printed.bound.generated,printed.bound.external two,printed.bound.service two⟩

theorem body [Meaning] (answers : Binding.Answers p d.inventory ls)
    {i : Nat} {f : Func} {gs : List Obligation} (slot : p.fns[i]? = some f)
    (present : f.body.isSome = true) (gen : HostQuestions.goals p f = some gs) :
    (i,gs) ∈ t.functions ∧ Wrapper.AllGoals p gs := by
  have ordered := (publicOnly ok).2.2.2.2.mpr answers
  obtain ⟨_,mem,chosen,valid⟩ := ordered.atBody slot present
  simp only [EchoProgram.picked,gen,Option.some.injEq] at chosen
  cases chosen
  exact ⟨mem,valid⟩

theorem generated [Meaning] (answers : Binding.Answers p d.inventory ls) :
    HostReserve.VC.Package.TranscriptDeclarations p ∧
    ∀ i f, p.fns[i]? = some f → f.body.isSome = true →
      ∃ gs, EchoProgram.picked p f = some gs ∧ (i,gs) ∈ t.functions ∧ Wrapper.AllGoals p gs := by
  have ordered := (publicOnly ok).2.2.2.2.mpr answers
  refine ⟨ordered.declarations,?_⟩
  intro i f slot present
  obtain ⟨gs,mem,chosen,good⟩ := ordered.atBody slot present
  exact ⟨gs,chosen,mem,good⟩

end Receipts.ServiceAnswers

#print axioms Receipts.ServiceAnswers.inspected
#print axioms Receipts.ServiceAnswers.publicOnly
#print axioms Receipts.ServiceAnswers.body
#print axioms Receipts.ServiceAnswers.generated
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
