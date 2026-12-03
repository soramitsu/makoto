import Makoto.Proof.Auto

/-! Goals in the shape Ukehi emits (A1 §8, ch. 04 §2): facts are not carried past a
loop cut, quantified claims stay closed under their binders, every statement adds its
equation and `wf` fact, Boolean temporaries are tested with `t = true`, and joins export
guarded facts. They exercise the strategies added for the real goals: backward chaining
through universal hypotheses, length nonnegativity, case splits of `Seq.update` under a
binder, enumeration of literal indices, product signs and existential witnesses. -/

namespace MakotoPkg

namespace Goals

-- Fill: the invariant over the written prefix is preserved by `a[i] = v; i = i + 1`.
def G1 : Prop :=
  ∀ (x0_a : List Int) (x0_v : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (x2_a : List Int) (t3_0 : Int) (x2_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (255 : Int))) →
    (h3 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h4 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h5 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h6 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h7 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < x1_i)) → ((Makoto.Seq.get x1_a b1_k) = x0_v)) →
    (h8 : t0_0 = (Makoto.Seq.len x1_a)) →
    (h9 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h10 : t1_0 = (decide (x1_i < t0_0))) →
    (h11 : t1_0 = true) →
    (h12 : t2_0 = x1_i) →
    (h13 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h14 : t2_0 < (Makoto.Seq.len x1_a)) →
    (h15 : x2_a = (Makoto.Seq.update x1_a t2_0 x0_v)) →
    (h16 : ((0 : Int) ≤ (Makoto.Seq.len x2_a)) ∧ (((Makoto.Seq.len x2_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_a)) → (((0 : Int) ≤ (Makoto.Seq.get x2_a w0)) ∧ ((Makoto.Seq.get x2_a w0) ≤ (255 : Int))))))) →
    (h17 : t3_0 = (x1_i + (1 : Int))) →
    (h18 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h19 : x2_i = t3_0) →
    (h20 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →
    (h21 : x2_i ≤ (Makoto.Seq.len x2_a)) →
    ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < x2_i)) → ((Makoto.Seq.get x2_a b1_k) = x0_v)

-- The `wf` of a written slice, stated as a quantified claim: the old `wf` on one side of
-- the `Seq.update` split, the written value's range on the other.
def G2 : Prop :=
  ∀ (x1_a : List Int) (x0_v : Int) (t2_0 : Int) (x2_a : List Int),
    (h1 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (255 : Int))) →
    (h2 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h3 : t2_0 < (Makoto.Seq.len x1_a)) →
    (h4 : x2_a = (Makoto.Seq.update x1_a t2_0 x0_v)) →
    ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_a)) → (((0 : Int) ≤ (Makoto.Seq.get x2_a w0)) ∧ ((Makoto.Seq.get x2_a w0) ≤ (255 : Int))))

-- Swap: two writes, the moved value and the frame at an untouched index.
def G3 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x0_j : Int) (x0_k : Int) (t0_0 : Int) (t1_0 : Int) (x1_a : List Int) (x2_a : List Int),
    (h1 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (Makoto.Seq.len x0_a))) →
    (h2 : ((0 : Int) ≤ x0_j) ∧ (x0_j < (Makoto.Seq.len x0_a))) →
    (h3 : t0_0 = (Makoto.Seq.get x0_a x0_i)) →
    (h4 : t1_0 = (Makoto.Seq.get x0_a x0_j)) →
    (h5 : x1_a = (Makoto.Seq.update x0_a x0_i t1_0)) →
    (h6 : x2_a = (Makoto.Seq.update x1_a x0_j t0_0)) →
    ((Makoto.Seq.len x2_a) = (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x2_a x0_j) = (Makoto.Seq.get x0_a x0_i)) ∧ ((x0_k ≠ x0_i) → ((x0_k ≠ x0_j) → ((Makoto.Seq.get x2_a x0_k) = (Makoto.Seq.get x0_a x0_k))))

-- Maximum of two: a Boolean temporary and the guarded join facts as Ukehi prints them.
def G4 : Prop :=
  ∀ (x0_a : Int) (x0_b : Int) (t0_0 : Bool) (x0_m : Int) (x1_m : Int) (x2_m : Int),
    (h1 : ((0 : Int) ≤ x0_a) ∧ (x0_a ≤ (4294967295 : Int))) →
    (h2 : ((0 : Int) ≤ x0_b) ∧ (x0_b ≤ (4294967295 : Int))) →
    (h3 : t0_0 = (decide (x0_a < x0_b))) →
    (h4 : (t0_0 = true) ∨ (t0_0 = false)) →
    (h5 : (t0_0 = true) → (x0_m = x0_b)) →
    (h6 : (t0_0 = true) → (((0 : Int) ≤ x0_m) ∧ (x0_m ≤ (4294967295 : Int)))) →
    (h7 : (t0_0 = false) → (x1_m = x0_a)) →
    (h8 : (t0_0 = false) → (((0 : Int) ≤ x1_m) ∧ (x1_m ≤ (4294967295 : Int)))) →
    (h9 : (t0_0 = true) → (x2_m = x0_m)) →
    (h10 : (t0_0 = false) → (x2_m = x1_m)) →
    (x2_m ≥ x0_a) ∧ ((x2_m ≥ x0_b) ∧ ((x2_m = x0_a) ∨ (x2_m = x0_b)))

-- A universal claim over the cells of a literal.
def G5 : Prop :=
  ∀ (x0_a : List Int),
    (h1 : x0_a = ([(5 : Int), (0 : Int), (255 : Int), (17 : Int), (3 : Int), (9 : Int), (200 : Int), (1 : Int)] : List Int)) →
    ∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))) → (((Makoto.Seq.get x0_a b0_i) ≤ (255 : Int)) ∧ ((Makoto.Seq.get x0_a b0_i) ≠ (256 : Int)))

-- An existential claim over the cells of a literal: the witness is a cell index.
def G6 : Prop :=
  ∀ (x0_a : List Int),
    (h1 : x0_a = ([(5 : Int), (7 : Int), (9 : Int)] : List Int)) →
    ∃ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))) ∧ ((Makoto.Seq.get x0_a b0_i) = (7 : Int))

-- Sortedness of a literal of 12 cells: 14 cases for each index.
def G7 : Prop :=
  ∀ (x0_a : List Int),
    (h1 : x0_a = ([(1 : Int), (2 : Int), (3 : Int), (4 : Int), (5 : Int), (6 : Int), (7 : Int), (8 : Int), (9 : Int), (10 : Int), (11 : Int), (12 : Int)] : List Int)) →
    ∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))) → (∀ b1_j : Int, ((b0_i ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b0_i) ≤ (Makoto.Seq.get x0_a b1_j)))

-- Rejected: an unsorted literal.
def G8 : Prop :=
  ∀ (x0_a : List Int),
    (h1 : x0_a = ([(1 : Int), (3 : Int), (2 : Int)] : List Int)) →
    ∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))) → (∀ b1_j : Int, ((b0_i ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b0_i) ≤ (Makoto.Seq.get x0_a b1_j)))

-- Lengths threaded through versions: two slices at a loop cut, one written.
def G9 : Prop :=
  ∀ (x0_a : List Int) (x0_b : List Int) (x1_a : List Int) (x1_b : List Int) (x1_i : Int) (x2_b : List Int) (t0_0 : Int),
    (h1 : (Makoto.Seq.len x0_a) = (Makoto.Seq.len x0_b)) →
    (h2 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h3 : (Makoto.Seq.len x1_b) = (Makoto.Seq.len x0_b)) →
    (h4 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h5 : x1_i < (Makoto.Seq.len x1_a)) →
    (h6 : t0_0 = (Makoto.Seq.get x1_a x1_i)) →
    (h7 : x2_b = (Makoto.Seq.update x1_b x1_i t0_0)) →
    (x1_i < (Makoto.Seq.len x2_b)) ∧ ((Makoto.Seq.get x2_b x1_i) = (Makoto.Seq.get x1_a x1_i))

-- A quantified claim opened before the hypotheses about both versions are instantiated.
def G10 : Prop :=
  ∀ (x0_a : List Int) (x1_a : List Int),
    (h1 : ∀ b0_k : Int, (((0 : Int) ≤ b0_k) ∧ (b0_k < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b0_k) < (100 : Int))) →
    (h2 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h3 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a b1_k) = ((Makoto.Seq.get x0_a b1_k) + (1 : Int)))) →
    ∀ b2_k : Int, (((0 : Int) ≤ b2_k) ∧ (b2_k < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a b2_k) ≤ (100 : Int))

-- An exported `assert exists` used later: the existential hypothesis opens its witness.
def G11 : Prop :=
  ∀ (x0_a : List Int) (x0_x : Int),
    (h1 : ∀ b0_k : Int, (((0 : Int) ≤ b0_k) ∧ (b0_k < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b0_k) < (10 : Int))) →
    (h2 : ∃ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) ∧ ((Makoto.Seq.get x0_a b1_i) = x0_x)) →
    x0_x < (10 : Int)

-- An existential claim whose witness is a ground term of the goal.
def G12 : Prop :=
  ∀ (x0_a : List Int) (x0_x : Int) (x0_i : Int),
    (h1 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (Makoto.Seq.len x0_a))) →
    (h2 : (Makoto.Seq.get x0_a x0_i) = x0_x) →
    ∃ b0_k : Int, (((0 : Int) ≤ b0_k) ∧ (b0_k < (Makoto.Seq.len x0_a))) ∧ ((Makoto.Seq.get x0_a b0_k) = x0_x)

-- Rejected: `exists |x: nat| x + 1 == 0`.
def G13 : Prop :=
  ∃ b0_x : Int, ((0 : Int) ≤ b0_x) ∧ ((b0_x + (1 : Int)) = (0 : Int))

-- Rejected mutation of G1: the loop writes `v + 1`, so the extended prefix is not all `v`.
def G14 : Prop :=
  ∀ (x1_a : List Int) (x0_v : Int) (x1_i : Int) (x2_a : List Int),
    (h1 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < x1_i)) → ((Makoto.Seq.get x1_a b1_k) = x0_v)) →
    (h2 : ((0 : Int) ≤ x1_i) ∧ (x1_i < (Makoto.Seq.len x1_a))) →
    (h3 : x2_a = (Makoto.Seq.update x1_a x1_i (x0_v + (1 : Int)))) →
    ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (x1_i + (1 : Int)))) → ((Makoto.Seq.get x2_a b1_k) = x0_v)

-- Rejected: the range admits the index `len a`, where `get` is the carrier default 0.
-- Enumeration reaches that case outside the cells and leaves it open.
def G15 : Prop :=
  ∀ (x0_a : List Int),
    (h1 : x0_a = ([(1 : Int), (3 : Int)] : List Int)) →
    ∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i ≤ (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b0_i) ≥ (1 : Int))

end Goals
end MakotoPkg

namespace ShapesEvidence

open MakotoPkg.Goals

theorem fillPrefix : G1 := by unfold G1; ukehi_auto
theorem writtenWf : G2 := by unfold G2; ukehi_auto
theorem swapFrame : G3 := by unfold G3; ukehi_auto
theorem guardedJoin : G4 := by unfold G4; ukehi_auto
theorem literalBound : G5 := by unfold G5; ukehi_auto
theorem literalWitness : G6 := by unfold G6; ukehi_auto
theorem sortedLiteral12 : G7 := by unfold G7; ukehi_auto
theorem lengthThroughVersions : G9 := by unfold G9; ukehi_auto
theorem openedClaim : G10 := by unfold G10; ukehi_auto
theorem existsHypothesis : G11 := by unfold G11; ukehi_auto
theorem groundWitness : G12 := by unfold G12; ukehi_auto

theorem unsortedLiteral : ¬ G8 := by
  fail_if_success (have : G8 := by unfold G8; ukehi_auto)
  unfold G8
  intro h
  have := h _ rfl 1 (by decide) 2 (by decide)
  revert this
  decide

theorem natMinusOne : ¬ G13 := by
  fail_if_success (have : G13 := by unfold G13; ukehi_auto)
  unfold G13
  intro ⟨x, h0, h1⟩
  omega

theorem rejectWrongWrite : ¬ G14 := by
  fail_if_success (have : G14 := by unfold G14; ukehi_auto)
  unfold G14
  intro h
  have := h [0] 0 0 [1] (fun k hk => by omega) (by decide) (by decide) 0 (by decide)
  revert this
  decide

theorem rejectPastTheEnd : ¬ G15 := by
  fail_if_success (have : G15 := by unfold G15; ukehi_auto)
  unfold G15
  intro h
  have := h _ rfl 2 (by decide)
  revert this
  decide

end ShapesEvidence
