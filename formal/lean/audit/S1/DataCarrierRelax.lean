import HostTypedCarrierControl

/-! Preserve the whole logical row and all term names. The local
    solver must prove it without assuming the old fit for sequences. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def regular (x : Var) := decide (carrier x.ty = x.ty)

def relax (g : Obligation) : Obligation :=
  {g with binders := g.binders.filter regular}

variable {p : Schema.Program} {m : Meaning} {g : Obligation} {x : Var} {ρ : Valuation} {n : Nat}

theorem typing (fit : Admits p g.binders ρ) : Original p (relax g).binders ρ := by
  intro v hit
  obtain ⟨mem,good⟩ := List.mem_filter.mp hit
  have value := fit v mem
  rwa [← declaration,of_decide_eq_true good] at value

theorem liftProof (ok : @Obligation.Valid m p (relax g)) : Valid m p g :=
  fun ρ fit => ok ρ (typing fit)

theorem originalProof (ok : Valid m p g) : @Obligation.Valid m p g :=
  (originalMeaning m p g).mpr (.inr ok)

theorem iffRegular (plain : ¬ HasSeq g.binders) : relax g = g := by
  have keep : g.binders.filter regular = g.binders := by
    rw [List.filter_eq_self]
    intro v mem
    unfold regular
    cases h : v.ty <;> try exact decide_eq_true rfl
    exact (plain ⟨v,mem,_,h⟩).elim
  simp [relax,keep]

theorem nonempty (ok : accepted p n g.binders = true) :
    ∃ ρ, Admits p g.binders ρ ∧ Original p (relax g).binders ρ :=
  ⟨_,inhabited ok,typing (inhabited ok)⟩

theorem refute (ok : accepted p n g.binders = true) (m : Meaning) :
    ¬ @Obligation.Valid m p (relax (refutation g.binders)) :=
  fun proof => rejectFalse (supplies ok) m (liftProof proof)

#print axioms typing
#print axioms liftProof
#print axioms originalProof
#print axioms iffRegular
#print axioms nonempty
#print axioms refute
end Makoto.S1.Raw.Full.Goal.Carriers
