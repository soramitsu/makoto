import HostTypedMeaningApply

/-! Structural comparison below every quantifier and match. The free
    variables used to derive each application domain retain their
    original values even as a pattern opens a fresh payload. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def scan (p : Schema.Program) (r : Table) (g : Obligation) : Term → Bool
  | .app i args => decide (i < p.specFns.length) && allowed p g r i args
  | .var _ | .int _ | .prop _ | .nil => true
  | .node _ _ a | .not a | .neg a | .bnot a | .test _ a | .pow a | .all _ _ a | .any _ _ a
  | .len a | .fill _ a | .field _ _ a | .isSome a | .tag _ a | .payload _ _ _ a => scan p r g a
  | .cons a b | .bin _ a b | .word _ _ _ a b | .get _ a b | .update _ _ a b => scan p r g a && scan p r g b
  | .ite a b c | .set _ a b c | .part a b c | .loan a b c | .pick _ _ _ a b c =>
    scan p r g a && scan p r g b && scan p r g c
  | .splice a b c d => scan p r g a && scan p r g b && scan p r g c && scan p r g d

variable {p : Schema.Program} {m target : Meaning} {g : Obligation} {r : Table}
    {ρ σ : Valuation} {t : Term}

theorem Stable.bound (env : Stable ρ σ) (i : Nat) (d : Image) :
    Stable ρ (σ.with (.bound i) d) := by
  intro j k
  simp [Valuation.with,env j k]

theorem Stable.opened (env : Stable ρ σ) (p : Schema.Program)
    (ty : Schema.Ty) (x : Option Nat) (d : Image) : Stable ρ (σ.opened p ty x d) := by
  cases x
  · exact env
  exact env.bound _ _

theorem unchanged (defs : accepts p r = true) (law : Follows p m)
    (facts : Facts p target g ρ) (env : Stable ρ σ) (ok : scan p r g t = true) :
    @Term.sem m p t σ = @Term.sem (interpretation p r) p t σ := by
  induction t generalizing σ with
  | var | int | prop | nil => rfl
  | app i args _ =>
    obtain ⟨bound,pass⟩ := Bool.and_eq_true_iff.mp ok
    exact application defs law facts env (of_decide_eq_true bound) pass
  | node _ _ a ih | not a ih | neg a ih | bnot a ih | test _ a ih | pow a ih | len a ih
  | fill _ a ih | field _ _ a ih | isSome a ih | tag _ a ih | payload _ _ _ a ih =>
    simp only [scan] at ok
    simp only [Term.sem,ih env ok]
  | all x ty a ih | any x ty a ih =>
    simp only [scan] at ok
    have same := fun d => ih (env.bound x d) ok
    simp only [Term.sem,same]
  | cons a b ia ib | bin _ a b ia ib | word _ _ _ a b ia ib | get _ a b ia ib | update _ _ a b ia ib =>
    simp only [scan,Bool.and_eq_true] at ok
    simp only [Term.sem,ia env ok.1,ib env ok.2]
  | ite a b c ia ib ic =>
    simp only [scan,Bool.and_eq_true] at ok
    simp only [Term.sem]
    rw [ia env ok.1.1,ib env ok.1.2,ic env ok.2]
  | set _ a b c ia ib ic | part a b c ia ib ic | loan a b c ia ib ic =>
    simp only [scan,Bool.and_eq_true] at ok
    simp only [Term.sem,ia env ok.1.1,ib env ok.1.2,ic env ok.2]
  | pick ty k x a b c ia ib ic =>
    simp only [scan,Bool.and_eq_true] at ok
    simp only [Term.sem]
    rw [ia env ok.1.1,ib (env.opened p ty x _) ok.1.2,ic env ok.2]
  | splice a b c d ia ib ic id =>
    simp only [scan,Bool.and_eq_true] at ok
    simp only [Term.sem,ia env ok.1.1.1,ib env ok.1.1.2,ic env ok.1.2,id env ok.2]

#print axioms Stable.bound
#print axioms Stable.opened
#print axioms unchanged
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Bounded
