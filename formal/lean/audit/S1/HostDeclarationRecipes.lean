import HostArrayRecipe
import DataSpecQuestions
import DataLemmaQuestions

/-! Check sufficient premises and conclusions on regenerated declaration
    questions, using only models that satisfy the program's own equations.
    A proof may request the carrier of the mathematical index at binder 1.
    This request is checked on the actual question before using its proof. -/
namespace Makoto.S1.Raw.Full.Goal.DeclarationRows
open Schema
set_option autoImplicit false

def Index (ρ : Valuation) (needs : Bool) : Prop :=
  needs = true → ∃ i : Int, ρ (.free 1 .MathInt) = .int i

structure Recipe (recognize : Schema.Program → Bool) where
  index : Bool
  hyps : List Term
  claim : Term
  proof : ∀ [m : Meaning] (p : Schema.Program) (ρ : Valuation), Follows p m → recognize p = true →
    Index ρ index → ArrayRecipe.Given p ρ hyps → claim.holds p ρ

variable {recognize : Schema.Program → Bool} {r : Recipe recognize}
  {g : Obligation} {p : Schema.Program}

def check (r : Recipe recognize) (g : Obligation) : Bool :=
  (!r.index || g.binders.any fun x => decide (x.id = 1 ∧ x.ty = .MathInt)) &&
    decide (r.claim = g.claim) && r.hyps.all fun h => decide (h ∈ g.hyps)

theorem valid [m : Meaning] (eqs : Follows p m) (seen : recognize p = true)
    (ok : check r g = true) : g.Valid p := by
  intro ρ fit hs
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨index,same⟩,mem⟩ := ok
  rw [← same]
  apply r.proof p ρ eqs seen
  · intro needed
    simp only [needed,Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at index
    obtain ⟨⟨i,t,z⟩,inside,rfl,rfl⟩ := index
    have has := fit _ inside
    change Fit p false .MathInt (ρ (.free 1 .MathInt)) at has
    generalize ρ (.free 1 .MathInt) = d at has ⊢
    cases has
    exact ⟨_,rfl⟩
  · exact fun h hIn => hs h (of_decide_eq_true (List.all_eq_true.mp mem h hIn))

def accepts (rs : List (Recipe recognize)) (g : Obligation) := rs.any fun r => check r g

theorem accepted [m : Meaning] {rs : List (Recipe recognize)}
    (eqs : Follows p m) (seen : recognize p = true)
    (ok : accepts rs g = true) : g.Valid p := by
  obtain ⟨r,_,h⟩ := List.any_eq_true.mp ok
  exact valid eqs seen h

def declarations (rs : List (Recipe recognize)) (examples : Schema.Program → Bool)
    (p : Schema.Program) : Bool :=
  recognize p &&
  ((List.range p.specFns.length).all fun i =>
    (SpecQuestions.goals p i).any fun qs => qs.all fun q => accepts rs q.obligation) &&
  ((List.range p.lemmas.length).all fun i =>
    (LemmaQuestions.goals p i).any fun qs => qs.all (accepts rs)) &&
  examples p

def Declarations [Meaning] (p : Schema.Program) : Prop :=
  (∀ i, i < p.specFns.length → ∃ qs, SpecQuestions.goals p i = some qs ∧
    ∀ q ∈ qs, q.obligation.Valid p) ∧
  (∀ i, i < p.lemmas.length → ∃ qs, LemmaQuestions.goals p i = some qs ∧
    ∀ q ∈ qs, q.Valid p) ∧
  ExampleGoals.Scalar.Verified p

theorem proved [m : Meaning] {rs : List (Recipe recognize)} {examples : Schema.Program → Bool}
    (eqs : Follows p m) (ex : examples p = true → ExampleGoals.Scalar.Verified p)
    (ok : declarations rs examples p = true) : Declarations p := by
  simp only [declarations,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨seen,specs⟩,lemmas⟩,examplesOK⟩ := ok
  refine ⟨?_,?_,ex examplesOK⟩
  · intro i lt
    have answer := List.all_eq_true.mp specs i (List.mem_range.mpr lt)
    rw [Option.any_eq_true] at answer
    obtain ⟨qs,read,answers⟩ := answer
    exact ⟨qs,read,fun q mem => accepted eqs seen (List.all_eq_true.mp answers q mem)⟩
  · intro i lt
    have answer := List.all_eq_true.mp lemmas i (List.mem_range.mpr lt)
    rw [Option.any_eq_true] at answer
    obtain ⟨qs,read,answers⟩ := answer
    exact ⟨qs,read,fun q mem => accepted eqs seen (List.all_eq_true.mp answers q mem)⟩

end Makoto.S1.Raw.Full.Goal.DeclarationRows
