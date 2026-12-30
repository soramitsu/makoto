import HostMixedPrinted

/-! Recover every example, including definedness and refinement questions,
    from its observed keys. Prefix counts in the identifier come from the
    preceding questions of the same example. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

abbrev Row := ExampleGoals.Kind × Term

def exampleKey (e : Schema.Example) (qs : List Row) (j : Nat) (r : Row) :=
  label "example" (Ukehi.name e.name)
    ((((qs.map Ukehi.outcome).take j).map Prod.fst).reverse ++ []) (Ukehi.outcome r).1

variable {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}
    {profile : Profile} {seen : Ukehi.Inventory} {printed : List String}
    {i j : Nat} {e : Schema.Example} {qs : List Row} {r : Row}

theorem present (labels : bindLabels p t seen profile = some ls)
    (source : p.examples[i]? = some e) (row : t.examples[i]? = some qs)
    (part : qs[j]? = some r) :
    (exampleKey e qs j r,.example r.2) ∈ ls := by
  have emitted : (exampleKey e qs j r,Ukehi.Claim.example r.2) ∈
      emit "example" (p.examples.map fun x => Ukehi.name x.name)
        (t.examples.map (·.map Ukehi.outcome)) := by
    apply List.mem_flatMap.mpr
    refine ⟨(Ukehi.name e.name,qs.map Ukehi.outcome),?_,?_⟩
    · exact List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr
        ⟨by simp [source],by simp [row]⟩⟩
    exact List.mem_of_getElem? (numberAt "example" (Ukehi.name e.name) [] (qs.map Ukehi.outcome)
      (n := j) (d := Ukehi.outcome r) (by simp [part]))
  cases profile with
  | one =>
    simp only [bindLabels,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Static.guarded,Option.pure_def,Option.some.injEq] at labels
    obtain ⟨_,_,rfl⟩ := labels
    exact List.mem_append_right _ emitted
  | two =>
    simp only [bindLabels,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at labels
    obtain ⟨_,_,rfl⟩ := labels
    exact List.mem_append_right _ emitted

def Recorded (p : Schema.Program) (seen : Ukehi.Inventory) (ls : List Ukehi.Line)
    (printed : List String) (k : Ukehi.Label) (t : Term) : Prop :=
  ∃ (n : Nat) (z c : String), seen.goals[n]? = some k ∧
    lookup ls k.id = [(k,.example t)] ∧ printed[n]? = some z ∧
    expr p [] 512 [] t = some c ∧ z = suffix k ++ fragment [] [] c

theorem record (h : Printed p t profile seen ls printed)
    (labels : bindLabels p t seen profile = some ls)
    (source : p.examples[i]? = some e) (row : t.examples[i]? = some qs)
    (part : qs[j]? = some r) :
    Recorded p seen ls printed (exampleKey e qs j r) r.2 := by
  have here := present labels source row part
  obtain ⟨n,pos⟩ := List.mem_iff_getElem?.mp here
  obtain ⟨z,atText,rendered⟩ := h.output.indexed n _ pos
  obtain ⟨_,c,good,same⟩ := exampleText rendered
  exact ⟨n,z,c,by rw [← h.bound.labels,List.getElem?_map,pos];rfl,
    singleton h.bound.keys here,atText,good,same⟩

theorem Recorded.holds [Meaning] {k : Ukehi.Label} {t : Term}
    (h : Recorded p seen ls printed k t) (yes : Answers p seen ls) (ρ : Valuation) :
    t.holds p ρ := by
  obtain ⟨_,_,_,pos,only,_,_,_⟩ := h
  obtain ⟨_,accepted,truth⟩ := yes k (List.mem_of_getElem? pos)
  cases List.cons.inj (only.symm.trans accepted) |>.1
  exact truth ρ

/-- The sign changes only the postcondition check. Every positive and
    negative example still needs all the preceding questions. -/
theorem fromKeys [Meaning] (h : Printed p t profile seen ls printed)
    (labels : bindLabels p t seen profile = some ls) (yes : Answers p seen ls)
    (source : p.examples[i]? = some e) :
    ∃ qs ds q, t.examples[i]? = some qs ∧ ExampleGoals.prepare p e = some (ds,q) ∧
      (∀ (j : Nat) r, qs[j]? = some r → Recorded p seen ls printed (exampleKey e qs j r) r.2) ∧
      ∀ ρ, (∀ d ∈ ds, d.2.holds p ρ) ∧ (∀ u ∈ q.wellFormed, u.holds p ρ) ∧
        (∀ u ∈ q.requires, u.holds p ρ) ∧ ((∀ u ∈ q.ensures, u.holds p ρ) ↔ e.positive = true) ∧
        (e.positive = false ↔ ∃ u ∈ q.ensures, ¬u.holds p ρ) := by
  have made := h.bound.generated
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at made
  obtain ⟨_,_,_,_,_,_,_,generated,rfl⟩ := made
  obtain ⟨qs,row,issued⟩ := (indexed generated).indexed i e source
  obtain ⟨ds,q,plan,_⟩ := ExampleGoals.transcriptMeaning (ρ := fun _ => .unit) issued
  have each (j : Nat) r (part : qs[j]? = some r) := record h labels source row part
  refine ⟨qs,ds,q,row,plan,each,?_⟩
  intro ρ
  obtain ⟨_,_,same,iff⟩ := ExampleGoals.transcriptMeaning (ρ := ρ) issued
  cases Option.some.inj (plan.symm.trans same)
  have all (r : Row) (mem : r ∈ qs) : r.2.holds p ρ := by
    obtain ⟨j,part⟩ := List.mem_iff_getElem?.mp mem
    exact (each j r part).holds yes ρ
  obtain ⟨valid,wf,pre,sign⟩ := iff.mp all
  refine ⟨valid,wf,pre,sign,?_⟩
  rw [← Bool.not_eq_true,← sign]
  simp

#print axioms present
#print axioms record
#print axioms Recorded.holds
#print axioms fromKeys
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
