import Makoto.Proof.Auto

namespace MakotoPkg
noncomputable section

def m_divrem.sf_invalid (x0_x : Int) (x0_y : Int) : Prop :=
  (x0_y = (0 : Int)) ∨ ((x0_x = (-2147483648 : Int)) ∧ (x0_y = (-1 : Int)))

def m_divrem.sf_divrem (x0_x : Int) (x0_y : Int) (x0_quotient : Bool) : Option Int :=
  @ite (Option Int) (MakotoPkg.m_divrem.sf_invalid x0_x x0_y) (Classical.propDecidable _) (none : Option Int) (some (if x0_quotient = true then (if (0 : Int) ≤ x0_x then (x0_x / x0_y) else (-((-x0_x) / x0_y))) else (if (0 : Int) ≤ x0_x then (x0_x % x0_y) else (-((-x0_x) % x0_y)))))

def m_divrem.sf_quot (x0_x : Int) (x0_y : Int) : Option Int :=
  MakotoPkg.m_divrem.sf_divrem x0_x x0_y true

def m_divrem.sf_rem (x0_x : Int) (x0_y : Int) : Option Int :=
  MakotoPkg.m_divrem.sf_divrem x0_x x0_y false

end
end MakotoPkg

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (t0_0 : Bool) (t2_0 : Bool) (t3_0 : Bool),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (h3 : t0_0 = (decide (x0_y = (0 : Int)))) →
    (h4 : t0_0 = false) →
    (h5 : t2_0 = (decide (x0_x = (-2147483648 : Int)))) →
    (h6 : (t2_0 = true) ∨ (t2_0 = false)) →
    (h7 : (t2_0 = true) → (t3_0 = (decide (x0_y = (-1 : Int))))) →
    (h8 : (t2_0 = true) → (t3_0 = false)) →
    (x0_y ≠ (0 : Int)) ∧ (¬ ((x0_x = (-2147483648 : Int)) ∧ (x0_y = (-1 : Int))))

def G2 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (t0_0 : Bool) (t1_0 : Option Int),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (h3 : t0_0 = (decide (x0_y = (0 : Int)))) →
    (h4 : t0_0 = true) →
    (h5 : t1_0 = (none : Option Int)) →
    (h6 : ∀ w0 : Int, (t1_0 = (some w0)) → (((-2147483648 : Int) ≤ w0) ∧ (w0 ≤ (2147483647 : Int)))) →
    t1_0 = (MakotoPkg.m_divrem.sf_quot x0_x x0_y)

def G3 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (t0_0 : Bool) (t2_0 : Bool) (t3_0 : Bool) (t5_0 : Int) (t6_0 : Option Int),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (h3 : t0_0 = (decide (x0_y = (0 : Int)))) →
    (h4 : t0_0 = false) →
    (h5 : t2_0 = (decide (x0_x = (-2147483648 : Int)))) →
    (h6 : (t2_0 = true) ∨ (t2_0 = false)) →
    (h7 : (t2_0 = true) → (t3_0 = (decide (x0_y = (-1 : Int))))) →
    (h8 : (t2_0 = true) → (t3_0 = false)) →
    (h9 : t5_0 = (Int.tmod x0_x x0_y)) →
    (h10 : ((-2147483648 : Int) ≤ t5_0) ∧ (t5_0 ≤ (2147483647 : Int))) →
    (h11 : t6_0 = (some t5_0)) →
    (h12 : ∀ w0 : Int, (t6_0 = (some w0)) → (((-2147483648 : Int) ≤ w0) ∧ (w0 ≤ (2147483647 : Int)))) →
    t6_0 = (MakotoPkg.m_divrem.sf_rem x0_x x0_y)

def G4 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (((MakotoPkg.m_divrem.sf_quot x0_x x0_y) = (none : Option Int)) ↔ ((x0_y = (0 : Int)) ∨ ((x0_x = (-2147483648 : Int)) ∧ (x0_y = (-1 : Int))))) ∧ (((MakotoPkg.m_divrem.sf_rem x0_x x0_y) = (none : Option Int)) ↔ ((x0_y = (0 : Int)) ∨ ((x0_x = (-2147483648 : Int)) ∧ (x0_y = (-1 : Int)))))

def G5 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (x0_q : Int) (x0_r : Int),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (h3 : ((-2147483648 : Int) ≤ x0_q) ∧ (x0_q ≤ (2147483647 : Int))) →
    (h4 : ((-2147483648 : Int) ≤ x0_r) ∧ (x0_r ≤ (2147483647 : Int))) →
    (h5 : ¬ (MakotoPkg.m_divrem.sf_invalid x0_x x0_y)) →
    (h6 : (MakotoPkg.m_divrem.sf_quot x0_x x0_y) = (some x0_q)) →
    (h7 : (MakotoPkg.m_divrem.sf_rem x0_x x0_y) = (some x0_r)) →
    (x0_x = ((x0_q * x0_y) + x0_r)) ∧ (((if (0 : Int) ≤ x0_r then x0_r else (-x0_r)) < (if (0 : Int) ≤ x0_y then x0_y else (-x0_y))) ∧ ((x0_r = (0 : Int)) ∨ ((((0 : Int) < x0_r) ∧ ((0 : Int) < x0_x)) ∨ ((x0_r < (0 : Int)) ∧ (x0_x < (0 : Int))))))

def G6 : Prop :=
  ∀ (x0_x : Int) (t0_0 : Int),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : (0 : Int) ≤ x0_x) →
    (h3 : t0_0 = (Int.tdiv x0_x (2 : Int))) →
    (h4 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (1073741823 : Int))

def G7 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (t0_0 : Bool),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (h3 : t0_0 = (decide (x0_y = (0 : Int)))) →
    (h4 : t0_0 = false) →
    (x0_y ≠ (0 : Int)) ∧ (¬ ((x0_x = (-2147483648 : Int)) ∧ (x0_y = (-1 : Int))))

def G8 : Prop :=
  (some (-2 : Int)) = (MakotoPkg.m_divrem.sf_quot (-7 : Int) (3 : Int))

def G9 : Prop :=
  ¬ ((some (2 : Int)) = (MakotoPkg.m_divrem.sf_rem (-7 : Int) (3 : Int)))

def G10 : Prop :=
  ¬ ((some (-3 : Int)) = (MakotoPkg.m_divrem.sf_quot (-7 : Int) (3 : Int)))

def G11 : Prop :=
  (some (-1 : Int)) = (MakotoPkg.m_divrem.sf_rem (-7 : Int) (3 : Int))

def G12 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (t0_0 : Bool) (t2_0 : Bool) (t3_0 : Bool) (t5_0 : Int) (t6_0 : Option Int),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (h3 : t0_0 = (decide (x0_y = (0 : Int)))) →
    (h4 : t0_0 = false) →
    (h5 : t2_0 = (decide (x0_x = (-2147483648 : Int)))) →
    (h6 : (t2_0 = true) ∨ (t2_0 = false)) →
    (h7 : (t2_0 = true) → (t3_0 = (decide (x0_y = (-1 : Int))))) →
    (h8 : (t2_0 = true) → (t3_0 = false)) →
    (h9 : t5_0 = (Int.tdiv x0_x x0_y)) →
    (h10 : ((-2147483648 : Int) ≤ t5_0) ∧ (t5_0 ≤ (2147483647 : Int))) →
    (h11 : t6_0 = (some t5_0)) →
    (h12 : ∀ w0 : Int, (t6_0 = (some w0)) → (((-2147483648 : Int) ≤ w0) ∧ (w0 ≤ (2147483647 : Int)))) →
    t6_0 = (MakotoPkg.m_divrem.sf_quot x0_x x0_y)

def G13 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (t0_0 : Bool) (t1_0 : Option Int),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (h3 : t0_0 = (decide (x0_y = (0 : Int)))) →
    (h4 : t0_0 = true) →
    (h5 : t1_0 = (none : Option Int)) →
    (h6 : ∀ w0 : Int, (t1_0 = (some w0)) → (((-2147483648 : Int) ≤ w0) ∧ (w0 ≤ (2147483647 : Int)))) →
    t1_0 = (MakotoPkg.m_divrem.sf_rem x0_x x0_y)

def G14 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (t0_0 : Bool) (t2_0 : Bool) (t3_0 : Bool) (t4_0 : Option Int),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (h3 : t0_0 = (decide (x0_y = (0 : Int)))) →
    (h4 : t0_0 = false) →
    (h5 : t2_0 = (decide (x0_x = (-2147483648 : Int)))) →
    (h6 : t2_0 = true) →
    (h7 : t3_0 = (decide (x0_y = (-1 : Int)))) →
    (h8 : t3_0 = true) →
    (h9 : t4_0 = (none : Option Int)) →
    (h10 : ∀ w0 : Int, (t4_0 = (some w0)) → (((-2147483648 : Int) ≤ w0) ∧ (w0 ≤ (2147483647 : Int)))) →
    t4_0 = (MakotoPkg.m_divrem.sf_quot x0_x x0_y)

def G15 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (t0_0 : Bool) (t2_0 : Bool) (t3_0 : Bool) (t4_0 : Option Int),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (h3 : t0_0 = (decide (x0_y = (0 : Int)))) →
    (h4 : t0_0 = false) →
    (h5 : t2_0 = (decide (x0_x = (-2147483648 : Int)))) →
    (h6 : t2_0 = true) →
    (h7 : t3_0 = (decide (x0_y = (-1 : Int)))) →
    (h8 : t3_0 = true) →
    (h9 : t4_0 = (none : Option Int)) →
    (h10 : ∀ w0 : Int, (t4_0 = (some w0)) → (((-2147483648 : Int) ≤ w0) ∧ (w0 ≤ (2147483647 : Int)))) →
    t4_0 = (MakotoPkg.m_divrem.sf_rem x0_x x0_y)

end MakotoPkg.Goals

open MakotoPkg.Goals
namespace DivremEvidence

theorem guards : G1 := by unfold G1; ukehi_auto
theorem quotZero : G2 := by unfold G2; ukehi_auto
theorem remSuccess : G3 := by unfold G3; ukehi_auto
theorem noneExactly : G4 := by unfold G4; ukehi_auto
theorem nonnegativeHalf : G6 := by unfold G6; ukehi_auto
theorem truncateExample : G8 := by unfold G8; ukehi_auto
theorem wrongRemExample : G9 := by unfold G9; ukehi_auto
theorem wrongQuotExample : G10 := by unfold G10; ukehi_auto
theorem remExample : G11 := by unfold G11; ukehi_auto
theorem quotSuccess : G12 := by unfold G12; ukehi_auto
theorem remZero : G13 := by unfold G13; ukehi_auto
theorem quotMin : G14 := by unfold G14; ukehi_auto
theorem remMin : G15 := by unfold G15; ukehi_auto

-- Script for the nonlinear identity and both signs of the divisor.
theorem modelLaws : G5 := by
  unfold G5
  intro x y q r _ _ _ _ valid hq hr
  have eqQ : q = Int.tdiv x y := by
    simp [MakotoPkg.m_divrem.sf_quot, MakotoPkg.m_divrem.sf_divrem, valid] at hq
    split at hq <;> simp_all [makoto_word]
  have eqR : r = Int.tmod x y := by
    simp [MakotoPkg.m_divrem.sf_rem, MakotoPkg.m_divrem.sf_divrem, valid] at hr
    split at hr <;> simp_all [makoto_word]
  subst q
  subst r
  refine ⟨(Int.tdiv_mul_add_tmod x y).symm, ?_, ?_⟩
  · have hy : y ≠ 0 := fun e => valid (Or.inl e)
    by_cases pos : 0 < y
    · have := Int.lt_tmod_of_pos x pos
      have := Int.tmod_lt_of_pos x pos
      split <;> split <;> omega
    · have hn : 0 < -y := by omega
      have hl := Int.lt_tmod_of_pos x hn
      have hu := Int.tmod_lt_of_pos x hn
      rw [Int.tmod_neg] at hl hu
      split <;> split <;> omega
  · by_cases hx : 0 ≤ x
    · have := Int.tmod_nonneg y hx
      by_cases x = 0
      · subst x; simp
      · omega
    · have hn := Int.tmod_nonneg y (show 0 ≤ -x by omega)
      rw [Int.neg_tmod] at hn
      omega

-- Mutation: retain the zero check and drop the signed overflow check.
theorem rejectMissingGuard : ¬ G7 := by
  fail_if_success have : G7 := by unfold G7; ukehi_auto
  intro h
  exact (h (-2147483648) (-1) false (by decide) (by decide) rfl rfl).2 ⟨rfl, rfl⟩

end DivremEvidence
