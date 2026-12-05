import Makoto

namespace MakotoPkg
noncomputable section

def m_hints.sf_half (x0_x : Int) : Int :=
  x0_x / (2 : Int)

def m_hints.sf_next (x0_x : Int) : Int :=
  x0_x + (1 : Int)

end
end MakotoPkg

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_x : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (65535 : Int))) →
    (x0_x / (256 : Int)) < (256 : Int)

def G2 : Prop :=
  ∀ (x0_x : Int) (x0_m : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (4294967295 : Int))) →
    (h2 : ((0 : Int) ≤ x0_m) ∧ (x0_m ≤ (4294967295 : Int))) →
    (Makoto.bxor (32 : Nat) false (Makoto.bxor (32 : Nat) false x0_x x0_m) x0_m) = x0_x

def G3 : Prop :=
  (Makoto.Seq.get ([(-8 : Int), (4 : Int)] : List Int) (0 : Int)) = (-8 : Int)

def G4 : Prop :=
  ∀ (x0_x : Int),
    (h1 : (0 : Int) ≤ x0_x) →
    (0 : Int) < (MakotoPkg.m_hints.sf_next (MakotoPkg.m_hints.sf_half x0_x))

def G5 : Prop :=
  ∀ (x0_o : Option Int),
    (h1 : match x0_o with | none => False | some b0_i => (b0_i = (5 : Int))) →
    x0_o = (some (5 : Int))

def G6 : Prop :=
  ∀ (x0_i : Int),
    (0 : Int) ≤ (if x0_i < (0 : Int) then (-x0_i) else x0_i)

def G7 : Prop :=
  ∀ (x0_v : Int) (x0_i : Int),
    (h1 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (3 : Int))) →
    (Makoto.Seq.get (Makoto.Seq.subrange (List.replicate (9 : Nat) x0_v) (2 : Int) (5 : Int)) x0_i) = x0_v

def G8 : Prop :=
  ∀ (x0_s : List Int) (x0_t : List Int) (x0_v : Int),
    (Makoto.Seq.get (Makoto.Seq.concat x0_s (Makoto.Seq.push x0_t x0_v)) ((Makoto.Seq.len x0_s) + (Makoto.Seq.len x0_t))) = x0_v

def G9 : Prop :=
  ∀ (x0_x : Int),
    (h1 : (10 : Int) ≤ x0_x) →
    (Makoto.toBool ((5 : Int) < x0_x)) = true

def G10 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (t0_0 : Int) (t1_0 : Int),
    (h1 : ((-2147483648 : Int) ≤ x0_x) ∧ (x0_x ≤ (2147483647 : Int))) →
    (h2 : ((-2147483648 : Int) ≤ x0_y) ∧ (x0_y ≤ (2147483647 : Int))) →
    (h3 : x0_x < (0 : Int)) →
    (h4 : (x0_y ≠ (0 : Int)) ∧ (¬ ((x0_x = (-2147483648 : Int)) ∧ (x0_y = (-1 : Int))))) →
    (h5 : t0_0 = (Int.tdiv x0_x x0_y)) →
    (h6 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h7 : t1_0 = (Int.tmod x0_x x0_y)) →
    (h8 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (t0_0 = (-((-x0_x) / x0_y))) ∧ (t1_0 = (-((-x0_x) % x0_y)))

end MakotoPkg.Goals

open MakotoPkg.Goals
namespace PortfolioEvidence

theorem arith : G1 := by unfold G1; ukehi_arith
theorem bits : G2 := by unfold G2; ukehi_bits
theorem compute : G3 := by unfold G3; ukehi_compute
theorem unfoldSeveral : G4 := by unfold G4; ukehi_unfold [MakotoPkg.m_hints.sf_next, MakotoPkg.m_hints.sf_half]
theorem matchHyp : G5 := by unfold G5; ukehi_auto
theorem conditionalGoal : G6 := by unfold G6; ukehi_auto
theorem repeatSlice : G7 := by unfold G7; ukehi_auto
theorem storedComparison : G9 := by unfold G9; ukehi_auto
theorem negativeDividend : G10 := by unfold G10; ukehi_auto

-- Nonlinear congruence can close a path directly, before model expansion.
theorem productAfterSwap (x y z : Int) (h : x * y = z) : y * x = z := by
  ukehi_auto

theorem closedArrayGuard :
    ∀ i : Int, 0 ≤ i → i < 128 →
      0 ≤ Makoto.Seq.get (List.replicate 128 (42 : Int)) i ∧
      Makoto.Seq.get (List.replicate 128 (42 : Int)) i ≤ 255 := by
  ukehi_auto

theorem symbolicRepeatGuard (n : Nat) :
    ∀ i : Int, 0 ≤ i → i < (n : Int) →
      Makoto.Seq.get (List.replicate n (42 : Int)) i = 42 := by
  ukehi_auto

-- Makoto's array literal is bound to a local before the quantified source assertion.
theorem localRepeatGuard (bytes : List Int) (h : bytes = List.replicate 128 42)
    (domain : Makoto.Seq.len bytes = 128 ∧ ∀ i : Int, 0 ≤ i → i < 128 →
      0 ≤ Makoto.Seq.get bytes i ∧ Makoto.Seq.get bytes i ≤ 255) :
    ∀ i : Int, 0 ≤ i ∧ i < Makoto.Seq.len bytes → Makoto.Seq.get bytes i = 42 := by
  ukehi_auto

theorem signedInterval : ∀ i : Int, -3 ≤ i ∧ i < 4 → i * i ≤ 9 := by
  ukehi_auto

theorem concatPush : G8 := by
  unfold G8
  intro s t v
  rw [Makoto.Seq.get_concat_right _ _ (by have := Makoto.Seq.len_nonneg t; omega),
      show Makoto.Seq.len s + Makoto.Seq.len t - Makoto.Seq.len s = Makoto.Seq.len t by omega,
      Makoto.Seq.get_push_last]

-- The target is the conclusion of the universal hypothesis. Backward chaining
-- determines all eleven value binders by unification, without enumerating tuples.
theorem tupleByUnification (p : Int → Int → Int → Int → Int → Int → Int → Int →
    Int → Int → Int → Prop)
    (h : ∀ a b c d e f g i j k m, p a b c d e f g i j k m) :
    p 0 1 0 1 0 1 0 1 0 1 0 := by
  ukehi_auto

-- Here the instance is needed as an arithmetic fact, so chaining does not apply.
-- The pool has four integer values. Their elevenfold product exceeds 1,024.
-- This provable goal must stay open until a script selects the tuple.
theorem tupleBudget (p : Int → Int → Int → Int → Int → Int → Int → Int →
    Int → Int → Int → Int)
    (h : ∀ a b c d e f g i j k m, p a b c d e f g i j k m = 0) :
    p 0 1 0 1 0 1 0 1 0 1 0 + 1 = 1 := by
  fail_if_success ukehi_auto
  have := h 0 1 0 1 0 1 0 1 0 1 0
  omega


end PortfolioEvidence

namespace FoldEvidence

-- Same nested domain and predecessor guards as generated recursive models.
noncomputable def sum (xs : List Int) (n : Int) : Int :=
  @dite Int ((∀ j : Int, 0 ≤ j → j < Makoto.Seq.len xs → 0 ≤ Makoto.Seq.get xs j) ∧
      1 ≤ n ∧ n ≤ Makoto.Seq.len xs) (Classical.propDecidable _)
    (fun _ => if _ : n = 1 then Makoto.Seq.get xs 0
      else sum xs (n - 1) + Makoto.Seq.get xs (n - 1))
    (fun _ => 0)
termination_by n.toNat
decreasing_by omega

theorem full : sum [2, 3, 5, 7] 4 = 17 := by
  ukehi_fold sum
  decide +kernel

theorem segment : sum [2, 3, 5, 7] 4 = 17 := by
  fail_if_success ukehi_fold sum from 5
  ukehi_fold sum from 2
  ukehi_fold sum
  decide +kernel

theorem invalidCell : sum [2, -1] 2 = 0 := by
  fail_if_success ukehi_fold sum
  rw [sum, dif_neg]
  intro h
  have := h.1 1 (by decide) (by decide)
  revert this
  decide +kernel

theorem outside : sum [2] 2 = 0 := by
  fail_if_success ukehi_fold sum
  rw [sum, dif_neg]
  intro h
  exact (by decide : ¬ ((2 : Int) ≤ Makoto.Seq.len [2])) h.2.2

end FoldEvidence
