import HostTypedCarrierScope

/-! Equality of the images and truth values under any two assignments
    to the same declared variables. Local bindings do not depend on
    ambient names, including in a nested match or quantified formula. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers.Scope
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 8192

variable {p : Schema.Program} {ρ σ : Valuation} {xs ys : List Name} {i : Nat}

def On (xs : List Name) (ρ σ : Valuation) := ∀ x ∈ xs, ρ x = σ x

private theorem both : On (xs ++ ys) ρ σ ↔ On xs ρ σ ∧ On ys ρ σ := by
  simp [On,List.mem_append,or_imp,forall_and]

private theorem enter (ok : On (closeName i xs) ρ σ) (d : Image) :
    On xs (ρ.with (.bound i) d) (σ.with (.bound i) d) := by
  intro x mem
  simp only [Valuation.with]
  split
  · rfl
  next ne => exact ok x (by simp [closeName,mem,ne])

variable [Meaning] {t : Term}

theorem agree (ok : On (names t) ρ σ) : t.sem p ρ = t.sem p σ := by
  induction t generalizing ρ σ with
  | var x =>
    have eq := ok x (by simp [names])
    simp only [Term.sem,eq]
  | int | prop | nil => rfl
  | all x ty a ih | any x ty a ih =>
    have eq : ∀ d, a.sem p (ρ.with (.bound x) d) = a.sem p (σ.with (.bound x) d) :=
      fun d => ih (enter ok d)
    simp only [Term.sem,eq]
  | node _ _ a ih | not a ih | neg a ih | bnot a ih | test _ a ih | pow a ih | len a ih
  | fill _ a ih | field _ _ a ih | isSome a ih | tag _ a ih | payload _ _ _ a ih | app _ a ih =>
    simp only [names] at ok
    simp only [Term.sem,ih ok]
  | cons a b ia ib | bin _ a b ia ib | word _ _ _ a b ia ib | get _ a b ia ib | update _ _ a b ia ib =>
    simp only [names,both] at ok
    simp only [Term.sem,ia ok.1,ib ok.2]
  | ite a b c ia ib ic | set _ a b c ia ib ic | part a b c ia ib ic | loan a b c ia ib ic =>
    simp only [names,both] at ok
    simp only [Term.sem]
    rw [ia ok.1.1,ib ok.1.2,ic ok.2]
  | splice a b c d ia ib ic id =>
    simp only [names,both] at ok
    simp only [Term.sem,ia ok.1.1.1,ib ok.1.1.2,ic ok.1.2,id ok.2]
  | pick ty k x s a rest is ia ir =>
    simp only [names,both] at ok
    have eq : ∀ d, a.sem p (ρ.opened p ty x d) = a.sem p (σ.opened p ty x d) := by
      intro d
      cases x with
      | none => exact ia ok.1.2
      | some x => exact ia (enter ok.1.2 _)
    simp only [Term.sem,is ok.1.1,ir ok.2,eq]

open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows

theorem closed {n : Nat} {c : Ukehi.Claim} (ok : valid p n c = true)
    (agreeOn : ∀ v ∈ variables c, ρ v.name = σ v.name) (mem : t ∈ terms c) :
    t.sem p ρ = t.sem p σ := by
  apply agree
  intro x used
  have declared := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok t mem)).1
  obtain ⟨v,here,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp declared x used)
  rw [← beq_iff_eq.mp eq]
  exact agreeOn v here

#print axioms agree
#print axioms closed
end Makoto.S1.Raw.Full.Goal.Carriers.Scope
