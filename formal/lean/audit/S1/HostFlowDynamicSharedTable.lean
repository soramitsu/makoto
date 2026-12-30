import HostFlowDynamicSharedBody

/-! Independent allocation audit data. The logical lists have no
    production receipt IDs. Every generated question, including the
    two arms of each export clause, remains a visible obligation. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Ukehi

structure Audit where
  logical : Packet

def generate (p : Schema.Program) (a : Interface) : Option Audit := do
  let rows ← (bodies p).mapM (inspect p a)
  guard (rows.all fun r => r.2.all fun g => !Discharged.internal g)
  let ss ← (List.range p.specFns.length).mapM (SpecQuestions.goals p)
  let ls ← (List.range p.lemmas.length).mapM (LemmaQuestions.goals p)
  let es ← p.examples.mapM (ExampleGoals.transcript p)
  return ⟨⟨rows,ss,ls,es⟩⟩

variable {p : Schema.Program} {t : Audit} {a : Interface}

theorem generated (gen : generate p a = some t) :
    (bodies p).mapM (inspect p a) = some t.logical.functions ∧
    (∀ r ∈ t.logical.functions, ∀ g ∈ r.2, Discharged.internal g = false) ∧
    (List.range p.specFns.length).mapM (SpecQuestions.goals p) = some t.logical.specs ∧
    (List.range p.lemmas.length).mapM (LemmaQuestions.goals p) = some t.logical.lemmas ∧
    p.examples.mapM (ExampleGoals.transcript p) = some t.logical.examples := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,List.all_eq_true,Bool.not_eq_true'] at gen
  obtain ⟨_,rows,_,all,_,ss,_,ls,_,es,rfl⟩ := gen
  exact ⟨rows,all,ss,ls,es⟩

theorem kept (gen : generate p a = some t) :
    Discharged.extra t.logical = [] ∧
    ∀ r ∈ t.logical.functions, Discharged.publicBody r = r.2 := by
  have checked := (generated gen).2.1
  constructor
  · apply List.filter_eq_nil_iff.mpr
    intro g mem
    obtain ⟨r,here,inside⟩ := List.mem_flatMap.mp mem
    simp [checked r here g inside]
  intro r here
  exact List.filter_eq_self.mpr fun g mem => by simp [checked r here g mem]

theorem sufficient [Meaning] (gen : generate p a = some t)
    (proof : ∀ g ∈ Discharged.published t.logical, g.valid p) :
    HostReserve.VC.Package.TranscriptDeclarations p ∧
    (∀ r ∈ t.logical.functions, ∀ g ∈ r.2, g.Valid p) := by
  obtain ⟨_,_,ss,ls,es⟩ := generated gen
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
  rw [← (kept gen).2 _ here] at mem
  exact proof (.obligation g) (.inl (.inr ⟨r,here,g,mem,rfl⟩))

#print axioms generated
#print axioms kept
#print axioms sufficient
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
