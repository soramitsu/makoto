import HostMixedDeclaredStream

/-! The restored list is a complete ordered question table exactly
    when every published claim and every held-back call law is valid.
    No Rust label, receipt, or success bit serves as validity evidence. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

open Ukehi

theorem buildSeries {α β : Type} {xs : List α} {f : α → Option β} {ys : List β}
    {good : β → Prop} (gen : xs.mapM f = some ys) (valid : ∀ y ∈ ys, good y) :
    Series xs f good ys :=
  ⟨gen,(indexed gen).size,(indexed gen).indexed,valid⟩

variable [Meaning] {p : Schema.Program} {t : Packet}

theorem publicValid (ok : Ordered p t) {g : Claim} (mem : g ∈ published t) : g.valid p := by
  simp only [published,List.mem_append,List.mem_flatMap,List.mem_map] at mem
  rcases mem with (((⟨qs,here,q,atQ,rfl⟩|⟨gs,here,g,atG,rfl⟩)|⟨r,here,q,atQ,rfl⟩)|
    ⟨xs,here,x,atX,rfl⟩)
  · exact ok.spec.valid _ here q atQ
  · exact ok.lemmaRows.valid _ here g atG
  · exact ok.body.valid _ here q (List.mem_filter.mp atQ).1
  · exact fun ρ => ok.ex.valid _ here ρ x atX

theorem extraValid (ok : Ordered p t) {g : Obligation} (mem : g ∈ extra t) :
    g.Valid p ∧ internal g = true := by
  obtain ⟨all,kind⟩ := List.mem_filter.mp mem
  obtain ⟨r,here,index⟩ := List.mem_flatMap.mp all
  exact ⟨ok.body.valid _ here g index,kind⟩

theorem restore (gen : generate p = some t)
    (observed : ∀ g ∈ published t, g.valid p)
    (laws : ∀ g ∈ extra t, g.Valid p) : Ordered p t := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at gen
  obtain ⟨_,fs,_,ss,_,ls,_,es,rfl⟩ := gen
  refine ⟨buildSeries fs ?_,buildSeries ss ?_,buildSeries ls ?_,buildSeries es ?_⟩
  · intro r mem g atG
    by_cases law : internal g = true
    · exact laws g (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r,mem,atG⟩,law⟩)
    apply observed (.obligation g)
    simp only [published,List.mem_append,List.mem_flatMap,List.mem_map]
    exact Or.inl (Or.inr ⟨r,mem,g,List.mem_filter.mpr ⟨atG,by simp [law]⟩,rfl⟩)
  · intro qs here q member
    apply observed (.obligation q.obligation)
    simp only [published,List.mem_append,List.mem_flatMap,List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨qs,here,q,member,rfl⟩))
  · intro gs here g member
    apply observed (.obligation g)
    simp only [published,List.mem_append,List.mem_flatMap,List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨gs,here,g,member,rfl⟩))
  · intro xs here ρ x member
    have good := observed (.example x.2) (by
      simp only [published,List.mem_append,List.mem_flatMap,List.mem_map]
      exact Or.inr ⟨xs,here,x,member,rfl⟩)
    exact good ρ

theorem divide (gen : generate p = some t) :
    Ordered p t ↔ (∀ g ∈ published t, g.valid p) ∧ (∀ g ∈ extra t, g.Valid p) :=
  ⟨fun h => ⟨fun _ mem => publicValid h mem,fun _ mem => (extraValid h mem).1⟩,
    fun pair => restore gen pair.1 pair.2⟩

#print axioms buildSeries
#print axioms publicValid
#print axioms extraValid
#print axioms restore
#print axioms divide
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
