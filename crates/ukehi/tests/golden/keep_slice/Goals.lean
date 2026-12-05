import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_a : List Int) (x1_a : List Int) (b0_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h3 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h4 : ((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x1_a))) →
    ((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x1_a))

def G2 : Prop :=
  ∀ (x0_a : List Int) (x1_a : List Int) (b0_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h3 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h4 : ((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x1_a))) →
    ((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))

def G3 : Prop :=
  ∀ (x0_a : List Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    ∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b0_i) = (Makoto.Seq.get x0_a b0_i))

end MakotoPkg.Goals
