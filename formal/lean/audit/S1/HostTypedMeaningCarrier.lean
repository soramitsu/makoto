import HostTypedMeaningRows
import HostLedgerDeclRows
import HostTypedCarrierValuation

/-! Lemma questions keep the original sequence variable names. Their
    carrier is an unbounded list, represented by the loose slice fit.
    Preserve each name and each hypothesis. Check a declaration proof
    independently whenever the original binder fit cannot be used. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open HostReserve.VC.Package.Ledger

abbrev carrier := Carriers.carrier

def Typed (p : Schema.Program) (ρ : Valuation) (g : Obligation) :=
  ∀ x ∈ g.binders, Fit p false (carrier x.ty) (ρ x.name)

def Valid (m : Meaning) (p : Schema.Program) (g : Obligation) :=
  ∀ ρ, Typed p ρ g → (∀ h ∈ g.hyps, @Term.holds m p h ρ) → @Term.holds m p g.claim ρ

def ordinary (g : Obligation) := g.binders.all fun x => decide (carrier x.ty = x.ty)

def restored (p : Schema.Program) (g : Obligation) :=
  recognized p && DeclarationRows.accepts Decl.recipes g

variable {p : Schema.Program} {m : Meaning} {g : Obligation}

theorem admits {ρ : Valuation} : Typed p ρ g ↔ Carriers.Admits p g.binders ρ := by
  simp only [Typed,Carriers.Admits,← Carriers.declaration,carrier]

theorem restoredValid (ok : restored p g = true) (eqs : Follows p m) : Valid m p g := by
  letI : Meaning := m
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,_,good⟩ := List.any_eq_true.mp right
  simp only [DeclarationRows.check,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨index,same⟩,mem⟩ := good
  intro ρ fit hs
  rw [← same]
  apply r.proof p ρ eqs left
  · intro needed
    simp only [needed,Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at index
    obtain ⟨⟨i,t,z⟩,inside,rfl,rfl⟩ := index
    have has := fit _ inside
    change Fit p false .MathInt (ρ (.free 1 .MathInt)) at has
    generalize ρ (.free 1 .MathInt) = d at has ⊢
    cases has
    exact ⟨_,rfl⟩
  exact fun h hIn => hs h (of_decide_eq_true (List.all_eq_true.mp mem h hIn))

theorem stronger (ok : Valid m p g) : @Obligation.Valid m p g := by
  intro ρ fit
  apply ok ρ
  intro x mem
  have shape := fit x mem
  generalize x.ty = t at shape ⊢
  cases t <;> try exact shape
  cases shape

theorem source (proof : @Obligation.Valid m p g)
    (ok : (ordinary g || restored p g) = true) (law : Follows p m) : Valid m p g := by
  rcases Bool.or_eq_true_iff.mp ok with plain | fixed
  · intro ρ fit
    apply proof ρ
    intro x mem
    rw [← of_decide_eq_true (List.all_eq_true.mp plain x mem)]
    exact fit x mem
  exact restoredValid fixed law

#print axioms admits
#print axioms restoredValid
#print axioms stronger
#print axioms source
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
