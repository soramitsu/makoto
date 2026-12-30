import DataGoalMeaning
import DataGoalGen

/-! Transfer a proved obligation to a larger set of specification
    functions. Every referenced slot, including those below a binder,
    must keep its original value and truth interpretation. -/
namespace Makoto.S1.Raw.Full.Goal.Erased
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

def mentions (S : Nat → Bool) : Term → Bool
  | .app i a => S i && mentions S a
  | .var _ | .int _ | .prop _ | .nil => true
  | .node _ _ a | .not a | .neg a | .bnot a | .test _ a | .pow a | .all _ _ a | .any _ _ a
  | .len a | .fill _ a | .field _ _ a | .isSome a | .tag _ a | .payload _ _ _ a => mentions S a
  | .cons a b | .bin _ a b | .word _ _ _ a b | .get _ a b | .update _ _ a b => mentions S a && mentions S b
  | .ite a b c | .set _ a b c | .part a b c | .loan a b c | .pick _ _ _ a b c =>
    mentions S a && mentions S b && mentions S c
  | .splice a b c d => mentions S a && mentions S b && mentions S c && mentions S d

variable {S : Nat → Bool} {M N : Meaning} {g : Obligation} {p : Program}

theorem sameTerm (agreement : Same M N S) {t : Term} (ok : mentions S t = true) (ρ : Valuation) :
    @Term.sem M p t ρ = @Term.sem N p t ρ := by
  induction t generalizing ρ with
  | var | int | prop | nil => rfl
  | app i a ih =>
    simp only [mentions,Bool.and_eq_true] at ok
    simp only [Term.sem,ih ok.2,(agreement i ok.1).1,(agreement i ok.1).2]
  | node _ _ a ih | not a ih | neg a ih | bnot a ih | test _ a ih | pow a ih | len a ih
  | fill _ a ih | field _ _ a ih | isSome a ih | tag _ a ih | payload _ _ _ a ih
  | all _ _ a ih | any _ _ a ih =>
    simp only [mentions] at ok
    simp only [Term.sem,ih ok]
  | cons a b ia ib | bin _ a b ia ib | word _ _ _ a b ia ib | get _ a b ia ib | update _ _ a b ia ib =>
    simp only [mentions,Bool.and_eq_true] at ok
    simp only [Term.sem,ia ok.1,ib ok.2]
  | ite a b c ia ib ic =>
    simp only [mentions,Bool.and_eq_true] at ok
    simp only [Term.sem]
    rw [ia ok.1.1,ib ok.1.2,ic ok.2]
  | set _ a b c ia ib ic | part a b c ia ib ic | loan a b c ia ib ic
  | pick _ _ _ a b c ia ib ic =>
    simp only [mentions,Bool.and_eq_true] at ok
    simp only [Term.sem,ia ok.1.1,ib ok.1.2,ic ok.2]
  | splice a b c d ia ib ic id =>
    simp only [mentions,Bool.and_eq_true] at ok
    simp only [Term.sem,ia ok.1.1.1,ib ok.1.1.2,ic ok.1.2,id ok.2]

def dependsOn (S : Nat → Bool) (g : Obligation) := mentions S g.claim && g.hyps.all (mentions S)

theorem transport (agreement : Same M N S) (ok : dependsOn S g = true)
    (proof : @Obligation.Valid M p g) : @Obligation.Valid N p g := by
  obtain ⟨claim,context⟩ := Bool.and_eq_true_iff.mp ok
  intro ρ typed facts
  unfold Term.holds
  rw [← sameTerm agreement claim]
  refine proof ρ typed (fun t inside => ?_)
  unfold Term.holds
  rw [sameTerm agreement (List.all_eq_true.mp context _ inside)]
  exact facts t inside

#print axioms sameTerm
#print axioms transport
end Makoto.S1.Raw.Full.Goal.Erased
