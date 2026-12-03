import Makoto.Proof.Auto
import Makoto.Proof.Termination

namespace InstantiationEvidence

-- A non-arithmetic conclusion cannot be handed to the integer solver. Its two
-- value arguments are quantified machine integers with interleaved guards.
theorem guardedTags (tags : Int → Int → Option Bool) (i j : Int)
    (h : ∀ x : Int, 0 ≤ x ∧ x ≤ 255 → ∀ y : Int, 0 ≤ y ∧ y ≤ 255 →
      tags x y = some true) (hi : 10 ≤ i ∧ i < 100) (hj : j = i + 1) :
    tags i j = some true := by ukehi_auto

-- The type of the second argument depends on the first argument.
theorem dependentDomain (n : Nat) (i : Fin n) (p : (m : Nat) → Fin m → Prop)
    (h : ∀ m : Nat, ∀ j : Fin m, p m j) : p n i := by ukehi_auto

-- Guarded facts remain implications when their guards do not follow.
theorem guardRequired :
    ¬ (∀ (p : Int → Prop) (i : Int), (∀ j : Int, 0 ≤ j → p j) → p i) := by
  fail_if_success have : ∀ (p : Int → Prop) (i : Int), (∀ j : Int, 0 ≤ j → p j) → p i := by ukehi_auto
  intro h
  exact (by decide : ¬ (0 ≤ (-1 : Int))) (h (fun j => 0 ≤ j) (-1) (fun _ hj => hj))

-- The last path fact places the needed index in the source pool. It simplifies
-- to True; the earlier assignment also removes the temporary from the context.
end InstantiationEvidence

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_x : Int) (t0_0 : Int),
    (h1 : t0_0 = (x0_x + (1 : Int))) →
    (h2 : ∀ b0_i : Int, ((2 : Int) * b0_i) ≠ t0_0) →
    (h3 : (t0_0 % (2 : Int)) = (0 : Int)) →
    (h4 : (t0_0 / (2 : Int)) = (t0_0 / (2 : Int))) →
    False

end MakotoPkg.Goals

namespace InstantiationEvidence

theorem assertedWitness : MakotoPkg.Goals.G1 := by
  unfold MakotoPkg.Goals.G1
  ukehi_auto

end InstantiationEvidence

namespace MakotoPkg.m_model

noncomputable section

def sf_count (x0_n : Int) : Int :=
  if g0 : (0 : Int) ≤ x0_n then (if c1 : (0 : Int) < x0_n then ((1 : Int) + (MakotoPkg.m_model.sf_count (x0_n - (1 : Int)))) else (0 : Int)) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def sf_model (x0_n : Int) : Int :=
  MakotoPkg.m_model.sf_count x0_n

end
end MakotoPkg.m_model

namespace InstantiationEvidence
open MakotoPkg.m_model

-- Observe the actual unfolding phase on an open operand.
theorem recursiveBoundary (x : Int) (p : Int → Prop) (h : p (sf_count x)) :
    p (sf_model x) := by
  ukehi_specs
  guard_target =ₛ p (sf_count x)
  exact h

end InstantiationEvidence

namespace InstantiationEvidence

-- A recursive source equation used inside an uninterpreted application.
theorem nestedGuardedEquation (x : Int) (p : Int → Prop) (hx : (0 : Int) < x)
    (hp : p ((1 : Int) + MakotoPkg.m_model.sf_count (x - (1 : Int)))) :
    p (MakotoPkg.m_model.sf_count x) := by ukehi_auto

end InstantiationEvidence
