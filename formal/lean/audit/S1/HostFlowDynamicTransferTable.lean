import HostFlowDynamicTransferCall

/-! Regenerate all rows in declaration order. Consumers contribute
    the callee premises, contract duties and postconditions. Producers
    contribute both allocation outcomes, including when the producer
    is also called by a consumer in this package. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Ukehi

def inspect (p : Schema.Program) (a : Interface) (item : Func × Nat) :
    Option (Nat × List Obligation) := do
  let (f,i) := item
  if f.ret = .Unit then
    let j ← caller p a f
    let ds ← demands p f j
    let gs ← HeapAudit.questions p f
    return (i,ds ++ gs)
  else SharedAudit.inspect p a (f,i)

def generate (p : Schema.Program) (a : Interface) : Option Packet := do
  let rows ← (bodies p).mapM (inspect p a)
  guard (rows.all fun r => r.2.all fun g => !Discharged.internal g)
  let ss ← (List.range p.specFns.length).mapM (SpecQuestions.goals p)
  let ls ← (List.range p.lemmas.length).mapM (LemmaQuestions.goals p)
  let es ← p.examples.mapM (ExampleGoals.transcript p)
  return ⟨rows,ss,ls,es⟩

variable {p : Schema.Program} {a : Interface} {t : Packet}
  {f : Func} {i : Nat} {code : Block}

theorem generated (gen : generate p a = some t) :
    (bodies p).mapM (inspect p a) = some t.functions ∧
    (∀ r ∈ t.functions, ∀ g ∈ r.2, Discharged.internal g = false) ∧
    (List.range p.specFns.length).mapM (SpecQuestions.goals p) = some t.specs ∧
    (List.range p.lemmas.length).mapM (LemmaQuestions.goals p) = some t.lemmas ∧
    p.examples.mapM (ExampleGoals.transcript p) = some t.examples := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,List.all_eq_true,Bool.not_eq_true'] at gen
  obtain ⟨_,rows,_,all,_,ss,_,ls,_,es,rfl⟩ := gen
  exact ⟨rows,all,ss,ls,es⟩

theorem kept (gen : generate p a = some t) : Discharged.extra t = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro g mem
  obtain ⟨r,here,inside⟩ := List.mem_flatMap.mp mem
  simp [(generated gen).2.1 r here g inside]

def Producer (p : Schema.Program) (a : Interface) (t : Packet) (f : Func)
    (i : Nat) (code : Block) :=
  Export.Header p f a ∧ ∃ u n gs, (i,gs) ∈ t.functions ∧
    Export.scan p f a (Export.start f) code = some (u,n) ∧
    SharedAudit.questions p a f u = some gs

def Consumer (p : Schema.Program) (a : Interface) (t : Packet) (f : Func) (i : Nat) :=
  ∃ j ds gs, Consume.Checked p a f j ∧ demands p f j = some ds ∧
    HeapAudit.questions p f = some gs ∧ (i,ds ++ gs) ∈ t.functions

theorem selected (gen : generate p a = some t)
    (slot : p.fns[i]? = some f) (fn : f.body = some code) :
    Producer p a t f i code ∨ Consumer p a t f i := by
  have inside : (f,i) ∈ bodies p :=
    List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr slot,by simp [fn]⟩
  obtain ⟨k,atSlot⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨row,found,test⟩ := (Discharged.indexed (generated gen).1).indexed k _ atSlot
  simp only [inspect] at test
  split at test
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at test
    obtain ⟨_,h,_,call,_,post,rfl⟩ := test
    exact .inr ⟨_,_,_,checked h,call,post,List.mem_of_getElem? found⟩
  simp only [SharedAudit.inspect,fn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.exists] at test
  obtain ⟨_,good,x,n,cost,gs,ok,rfl⟩ := test
  exact .inl ⟨SharedAudit.header good,x,n,gs,List.mem_of_getElem? found,cost,ok⟩

theorem child {j : Consume.Job} (gen : generate p a = some t)
    (call : Consume.Checked p a f j) :
    ∃ gs, (j.caller.callee,gs) ∈ t.functions ∧
      SharedAudit.questions p a j.fn j.output = some gs := by
  rcases selected gen call.slot call.found with ⟨_,_,_,gs,slot,scan,asked⟩|other
  · cases Option.some.inj (scan.symm.trans call.scanned)
    exact ⟨gs,slot,asked⟩
  obtain ⟨_,_,_,nested,_⟩ := other
  cases nested.ret.symm.trans call.header.ret

theorem sufficient [Meaning] (gen : generate p a = some t)
    (proof : ∀ g ∈ Discharged.published t, g.valid p) :
    HostReserve.VC.Package.TranscriptDeclarations p ∧
    (∀ r ∈ t.functions, ∀ g ∈ r.2, g.Valid p) := by
  obtain ⟨_,all,ss,ls,es⟩ := generated gen
  simp only [Discharged.published,List.mem_append,List.mem_flatMap,List.mem_map] at proof
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i inside
    obtain ⟨qs,hit,read⟩ := (Discharged.indexed ss).indexed i i (by simp [inside])
    refine ⟨qs,read,?_⟩
    intro q here
    exact proof (.obligation q.obligation)
      (.inl (.inl (.inl ⟨qs,List.mem_of_getElem? hit,q,here,rfl⟩)))
  · intro i inside
    obtain ⟨gs,hit,read⟩ := (Discharged.indexed ls).indexed i i (by simp [inside])
    refine ⟨gs,read,?_⟩
    intro g here
    exact proof (.obligation g)
      (.inl (.inl (.inr ⟨gs,List.mem_of_getElem? hit,g,here,rfl⟩)))
  · intro e inside
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨gs,hit,read⟩ := (Discharged.indexed es).indexed i e slot
    obtain ⟨ds,q,first,_⟩ := ExampleGoals.transcriptMeaning (ρ := fun _ => .unit) read
    refine ⟨ds,q,first,?_⟩
    intro ρ
    obtain ⟨_,_,same,truth⟩ := ExampleGoals.transcriptMeaning (ρ := ρ) read
    cases Option.some.inj (first.symm.trans same)
    exact truth.mp fun x mem => proof (.example x.2)
      (.inr ⟨gs,List.mem_of_getElem? hit,x,mem,rfl⟩) ρ
  intro r here g mem
  have visible : g ∈ Discharged.publicBody r :=
    List.mem_filter.mpr ⟨mem,by simp [all r here g mem]⟩
  exact proof (.obligation g) (.inl (.inr ⟨r,here,g,visible,rfl⟩))

#print axioms generated
#print axioms kept
#print axioms selected
#print axioms child
#print axioms sufficient
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
