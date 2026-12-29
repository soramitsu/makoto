import HostFiniteAliases
import HostFiniteDerived

/-! Read the defining word expression from Core. Its value is shared
    by the specification interpreter and the generated postcondition. -/
namespace Makoto.S1.HostReserve.VC.Package.Mask
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Schema.Program} {i : Nat} {g : Obligation} {bytes : List UInt8}

def call (i : Nat) (x y : Term) := Term.app i (.cons x (.cons y .nil))
def word (x y : Term) := Term.word .bxor 32 false x y

theorem same [m : Meaning] (eqs : Follows p m) (ok : Law.lookup p i [0,1] Law.toggles = true)
    (x y : Term) (ρ : Valuation) :
    (call i x y).val p ρ = (word x y).val p ρ := by
  simp only [Law.lookup,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨f,at',params,body⟩ := ok
  unfold Law.toggles at body
  split at body <;> try contradiction
  rename_i shape
  simp only [call,word,Term.valApp,Term.valCons,Term.valNil,Image.childrenNode,Term.valWord]
  rw [(eqs i f _ at').1,shape]
  simp only [mean,View.given,params]
  change Image.int (wrap false 32 ((Full.word 32 (x.val p ρ).num ^^^
    Full.word 32 (y.val p ρ).num : Nat) : Int)) = _
  simp only [wordBits]
  exact congrArg Image.int (ofWord _ _ (by simp))

def accepts (p : Schema.Program) (g : Obligation) : Bool :=
  Laws.accepts p g || match g.claim with
  | .bin .eq a (.app i (.cons x (.cons y .nil))) =>
    Law.lookup p i [0,1] Law.toggles && Aliases.entails g.hyps a (word x y)
  | .bin .eq a b => Aliases.entails g.hyps a b
  | .bin .and (.bin .le _ a) _ =>
    decide (g.claim = a.range .Usize) && Aliases.wide g.hyps a
  | _ => false

theorem valid [m : Meaning] (eqs : Follows p m) (ok : accepts p g = true) : g.Valid p := by
  rcases Bool.or_eq_true_iff.mp ok with yes | hit
  · exact Laws.valid eqs yes
  intro ρ _ facts
  split at hit <;> try contradiction
  · rename_i a i x y eq
    obtain ⟨checked,alias⟩ := Bool.and_eq_true_iff.mp hit
    rw [eq,Term.holdsEq]
    exact (Aliases.carried facts alias).trans (same eqs checked x y ρ).symm
  · rename_i eq
    rw [eq,Term.holdsEq]
    exact Aliases.carried facts hit
  · obtain ⟨eq,wide⟩ := Bool.and_eq_true_iff.mp hit
    rw [of_decide_eq_true eq]
    exact Aliases.widened facts wide

def rule : Derived.Rule := ⟨accepts,fun eqs ok => valid eqs ok⟩
def verify (bytes : List UInt8) := Derived.verify rule id bytes

theorem fromBytes (ok : verify bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → ∀ next, @AllGoals m p next ∧ @Correct m p next :=
  Derived.fromBytes ok

#print axioms fromBytes
end Makoto.S1.HostReserve.VC.Package.Mask
