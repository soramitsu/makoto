import HostTypedCarrierValuation

/-! Identify precisely which checked contexts are empty for the
    unmodified Fit judgment. This distinguishes the carrier problem
    from inconsistent logical premises. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {n : Nat} {xs : List Var} {v : Var} {ρ : Valuation} {d : Image}

def Original (p : Schema.Program) (xs : List Var) (ρ : Valuation) : Prop :=
  ∀ v ∈ xs, Fit p false v.ty (ρ v.name)

def HasSeq (xs : List Var) := ∃ v ∈ xs, ∃ t, v.ty = .Seq t

theorem empty (bad : HasSeq xs) : ¬∃ ρ, Original p xs ρ := by
  obtain ⟨v,mem,t,eq⟩ := bad
  rintro ⟨σ,ok⟩
  have fail := ok v mem
  rw [eq] at fail
  cases fail

theorem same (ok : ¬HasSeq xs) : Original p xs ρ ↔ Admits p xs ρ := by
  have types : ∀ v ∈ xs, (SpecQuestions.binder v).ty = v.ty := by
    intro v mem
    rw [← declaration]
    cases eq : v.ty <;> try rfl
    exact False.elim (ok ⟨v,mem,_,eq⟩)
  constructor
  · intro orig v mem
    rw [types v mem]
    exact orig v mem
  intro good v mem
  have fit := good v mem
  rwa [types v mem] at fit

theorem originalIff (ok : accepted p n xs = true) :
    (∃ ρ, Original p xs ρ) ↔ ¬HasSeq xs := by
  constructor
  · exact fun any seq => empty seq any
  exact fun regular => ⟨_,(same regular).mpr (inhabited ok)⟩

def Valid (m : Meaning) (p : Schema.Program) (g : Obligation) : Prop :=
  ∀ ρ, Admits p g.binders ρ → (∀ h ∈ g.hyps, @Term.holds m p h ρ) →
    @Term.holds m p g.claim ρ

theorem originalMeaning (m : Meaning) (p : Schema.Program) (g : Obligation) :
    @Obligation.Valid m p g ↔ HasSeq g.binders ∨ Valid m p g := by
  by_cases seq : HasSeq g.binders
  · refine ⟨fun _ => .inl seq,?_⟩
    intro _ σ fit
    exact False.elim (empty seq ⟨σ,fit⟩)
  constructor
  · intro old
    exact .inr fun σ fit => old σ ((same seq).mpr fit)
  rintro (bad|proof) σ fit
  · exact False.elim (seq bad)
  exact proof σ ((same seq).mp fit)

#print axioms empty
#print axioms same
#print axioms originalIff
#print axioms originalMeaning
end Makoto.S1.Raw.Full.Goal.Carriers
