import HostTypedCarrierPacket

/-! A false claim with unchanged binders and no premises distinguishes
    the two quantifications without relying on a proof search failure.
    This is a semantic control, not a claim about the production verifier. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {n : Nat} {xs : List Var} {v : Var} {ρ : Valuation} {d : Image}

def refutation (xs : List Var) : Obligation := ⟨none,.assertion,xs,[],.prop false⟩

theorem rejectFalse (ok : Supplied p xs) (m : Meaning) :
    ¬ Valid m p (refutation xs) := by
  obtain ⟨σ,fit⟩ := ok.1
  intro proof
  have fail := proof σ fit (by simp [refutation])
  simp [refutation,Term.holds,Term.sem] at fail

theorem distinguish (ok : Supplied p xs) (m : Meaning) :
    @Obligation.Valid m p (refutation xs) ↔ HasSeq xs := by
  rw [originalMeaning,or_iff_left (rejectFalse ok m)]
  rfl

theorem preserve (ok : Supplied p xs) (m : Meaning) :
    (∀ g : Obligation, g.binders = xs → (@Obligation.Valid m p g ↔ Valid m p g)) ↔
      ¬HasSeq xs := by
  constructor
  · intro agree bad
    have old := (distinguish ok m).mpr bad
    exact rejectFalse ok m ((agree (refutation xs) rfl).mp old)
  intro no g sameBinders
  rw [originalMeaning,sameBinders,or_iff_right no]

#print axioms rejectFalse
#print axioms distinguish
#print axioms preserve
end Makoto.S1.Raw.Full.Goal.Carriers
