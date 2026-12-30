import HostFlowDynamicHeapBodies

/-! Independent audit data. This format has no production identifiers or
    receipt interpretation. Compare the lists of logical claims only.
    In particular no body obligation is silently filtered as a call law. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.HeapAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.StaticBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Ukehi

structure Audit where
  functions : List Body
  specs : List (List SpecQuestions.Question)
  lemmas : List (List Obligation)
  examples : Coverage.Transcript.Tls.Examples

def Audit.claims (a : Audit) : List Claim :=
  (a.specs.flatMap fun qs => qs.map (fun q => Claim.obligation q.obligation)) ++
  (a.lemmas.flatMap fun gs => gs.map Claim.obligation) ++
  (a.functions.flatMap fun r => r.goals.map Claim.obligation) ++
  (a.examples.flatMap fun xs => xs.map (fun x => Claim.example x.2))

def AllGoals (p : Schema.Program) (a : Audit) :=
  ∀ m, Raw.Full.Goal.Follows p m → ∀ g ∈ a.claims, @Claim.valid m p g

def Audit.logical (a : Audit) : Packet :=
  ⟨a.functions.map (fun r => (r.id,r.goals)),a.specs,a.lemmas,a.examples⟩

def generate (p : Schema.Program) (depth : Nat) : Option Audit := do
  let rows ← (bodies p).mapM (inspect p depth)
  guard (rows.all fun r => r.goals.all fun g => !Discharged.internal g)
  let ss ← (List.range p.specFns.length).mapM (SpecQuestions.goals p)
  let ls ← (List.range p.lemmas.length).mapM (LemmaQuestions.goals p)
  let es ← p.examples.mapM (ExampleGoals.transcript p)
  return ⟨rows,ss,ls,es⟩

variable {p : Schema.Program} {a : Audit} {depth : Nat}

theorem generated (gen : generate p depth = some a) :
    (bodies p).mapM (inspect p depth) = some a.functions ∧
    (∀ r ∈ a.functions, ∀ g ∈ r.goals, Discharged.internal g = false) ∧
    (List.range p.specFns.length).mapM (SpecQuestions.goals p) = some a.specs ∧
    (List.range p.lemmas.length).mapM (LemmaQuestions.goals p) = some a.lemmas ∧
    p.examples.mapM (ExampleGoals.transcript p) = some a.examples := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,List.all_eq_true,Bool.not_eq_true'] at gen
  obtain ⟨_,rows,_,all,_,ss,_,ls,_,es,rfl⟩ := gen
  exact ⟨rows,all,ss,ls,es⟩

theorem claims (gen : generate p depth = some a) :
    Discharged.published a.logical = a.claims ∧ Discharged.extra a.logical = [] := by
  have kept := (generated gen).2.1
  constructor
  · simp only [Discharged.published,Audit.logical,Audit.claims,List.flatMap_map]
    have same : (a.functions.flatMap fun r =>
        (Discharged.publicBody (r.id,r.goals)).map Claim.obligation) =
        a.functions.flatMap fun r => r.goals.map Claim.obligation := by
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro r here
      have all : Discharged.publicBody (r.id,r.goals) = r.goals :=
        List.filter_eq_self.mpr fun g mem => by simp [kept r here g mem]
      rw [all]
    rw [same]
  · apply List.filter_eq_nil_iff.mpr
    intro g mem
    simp only [Audit.logical,List.mem_flatMap,List.mem_map] at mem
    obtain ⟨_,⟨r,here,rfl⟩,inside⟩ := mem
    simp [kept r here g inside]

theorem sameGoals (gen : generate p depth = some a) :
    Generated.AllGoals p a.logical ↔ AllGoals p a := by
  unfold Generated.AllGoals AllGoals
  rw [(claims gen).1]

theorem sufficient [Meaning] (gen : generate p depth = some a)
    (proof : ∀ g ∈ a.claims, g.valid p) :
    HostReserve.VC.Package.TranscriptDeclarations p ∧ Across.Table p := by
  obtain ⟨fs,_,ss,ls,es⟩ := generated gen
  simp only [Audit.claims,List.mem_append,List.mem_flatMap,List.mem_map] at proof
  refine ⟨⟨?_,?_,?_⟩,covers fs ?_⟩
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
  exact proof (.obligation g) (.inl (.inr ⟨r,here,g,mem,rfl⟩))

#print axioms generated
#print axioms claims
#print axioms sameGoals
#print axioms sufficient
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.HeapAudit
