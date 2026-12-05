import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_a : List Int) (x1_a : List Int) (b0_k : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h3 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h4 : ((0 : Int) ≤ b0_k) ∧ (b0_k < (Makoto.Seq.len x1_a))) →
    ((0 : Int) ≤ b0_k) ∧ (b0_k < (Makoto.Seq.len x1_a))

def G2 : Prop :=
  ∀ (x0_a : List Int) (x1_a : List Int) (b0_k : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h3 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h4 : ((0 : Int) ≤ b0_k) ∧ (b0_k < (Makoto.Seq.len x1_a))) →
    ((0 : Int) ≤ b0_k) ∧ (b0_k < (Makoto.Seq.len x0_a))

def G3 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    x0_i ≤ (Makoto.Seq.len x0_a)

def G4 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (b1_k : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : x0_i ≤ (Makoto.Seq.len x0_a)) →
    (h5 : ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x0_a))) →
    ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x0_a))

def G5 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (b1_k : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : x0_i ≤ (Makoto.Seq.len x0_a)) →
    (h5 : ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x0_a))) →
    ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x0_a))

def G6 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : x0_i ≤ (Makoto.Seq.len x0_a)) →
    ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_k) = (Makoto.Seq.get x0_a b1_k))

def G7 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (b1_k : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h5 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h8 : ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x1_a))) →
    ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x1_a))

def G8 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (b1_k : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h5 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h8 : ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x1_a))) →
    ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x0_a))

def G9 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (x0_x : Int) (x2_a : List Int) (t3_0 : Int) (x2_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h5 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h8 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a b1_k) = (Makoto.Seq.get x0_a b1_k))) →
    (h9 : t0_0 = (Makoto.Seq.len x1_a)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    (h13 : t2_0 = x1_i) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x1_a)) →
    (h16 : x0_x = (Makoto.Seq.get x1_a t2_0)) →
    (h17 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →
    (h18 : x2_a = (Makoto.Seq.update x1_a t2_0 x0_x)) →
    (h19 : ((0 : Int) ≤ (Makoto.Seq.len x2_a)) ∧ (((Makoto.Seq.len x2_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_a)) → (((0 : Int) ≤ (Makoto.Seq.get x2_a w0)) ∧ ((Makoto.Seq.get x2_a w0) ≤ (255 : Int))))))) →
    (h20 : t3_0 = (x1_i + (1 : Int))) →
    (h21 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h22 : x2_i = t3_0) →
    (h23 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →
    x2_i ≤ (Makoto.Seq.len x2_a)

def G10 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (x0_x : Int) (x2_a : List Int) (t3_0 : Int) (x2_i : Int) (b1_k : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h5 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h8 : ∀ z0 : Int, (((0 : Int) ≤ z0) ∧ (z0 < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a z0) = (Makoto.Seq.get x0_a z0))) →
    (h9 : t0_0 = (Makoto.Seq.len x1_a)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    (h13 : t2_0 = x1_i) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x1_a)) →
    (h16 : x0_x = (Makoto.Seq.get x1_a t2_0)) →
    (h17 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →
    (h18 : x2_a = (Makoto.Seq.update x1_a t2_0 x0_x)) →
    (h19 : ((0 : Int) ≤ (Makoto.Seq.len x2_a)) ∧ (((Makoto.Seq.len x2_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_a)) → (((0 : Int) ≤ (Makoto.Seq.get x2_a w0)) ∧ ((Makoto.Seq.get x2_a w0) ≤ (255 : Int))))))) →
    (h20 : t3_0 = (x1_i + (1 : Int))) →
    (h21 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h22 : x2_i = t3_0) →
    (h23 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →
    (h24 : x2_i ≤ (Makoto.Seq.len x2_a)) →
    (h25 : ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x2_a))) →
    ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x2_a))

def G11 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (x0_x : Int) (x2_a : List Int) (t3_0 : Int) (x2_i : Int) (b1_k : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h5 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h8 : ∀ z0 : Int, (((0 : Int) ≤ z0) ∧ (z0 < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a z0) = (Makoto.Seq.get x0_a z0))) →
    (h9 : t0_0 = (Makoto.Seq.len x1_a)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    (h13 : t2_0 = x1_i) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x1_a)) →
    (h16 : x0_x = (Makoto.Seq.get x1_a t2_0)) →
    (h17 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →
    (h18 : x2_a = (Makoto.Seq.update x1_a t2_0 x0_x)) →
    (h19 : ((0 : Int) ≤ (Makoto.Seq.len x2_a)) ∧ (((Makoto.Seq.len x2_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_a)) → (((0 : Int) ≤ (Makoto.Seq.get x2_a w0)) ∧ ((Makoto.Seq.get x2_a w0) ≤ (255 : Int))))))) →
    (h20 : t3_0 = (x1_i + (1 : Int))) →
    (h21 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h22 : x2_i = t3_0) →
    (h23 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →
    (h24 : x2_i ≤ (Makoto.Seq.len x2_a)) →
    (h25 : ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x2_a))) →
    ((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x0_a))

def G12 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (x0_x : Int) (x2_a : List Int) (t3_0 : Int) (x2_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h5 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h8 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a b1_k) = (Makoto.Seq.get x0_a b1_k))) →
    (h9 : t0_0 = (Makoto.Seq.len x1_a)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    (h13 : t2_0 = x1_i) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x1_a)) →
    (h16 : x0_x = (Makoto.Seq.get x1_a t2_0)) →
    (h17 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →
    (h18 : x2_a = (Makoto.Seq.update x1_a t2_0 x0_x)) →
    (h19 : ((0 : Int) ≤ (Makoto.Seq.len x2_a)) ∧ (((Makoto.Seq.len x2_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_a)) → (((0 : Int) ≤ (Makoto.Seq.get x2_a w0)) ∧ ((Makoto.Seq.get x2_a w0) ≤ (255 : Int))))))) →
    (h20 : t3_0 = (x1_i + (1 : Int))) →
    (h21 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h22 : x2_i = t3_0) →
    (h23 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →
    (h24 : x2_i ≤ (Makoto.Seq.len x2_a)) →
    ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x2_a))) → ((Makoto.Seq.get x2_a b1_k) = (Makoto.Seq.get x0_a b1_k))

def G13 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (x0_x : Int) (x2_a : List Int) (t3_0 : Int) (x2_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h5 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h8 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a b1_k) = (Makoto.Seq.get x0_a b1_k))) →
    (h9 : t0_0 = (Makoto.Seq.len x1_a)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    (h13 : t2_0 = x1_i) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x1_a)) →
    (h16 : x0_x = (Makoto.Seq.get x1_a t2_0)) →
    (h17 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →
    (h18 : x2_a = (Makoto.Seq.update x1_a t2_0 x0_x)) →
    (h19 : ((0 : Int) ≤ (Makoto.Seq.len x2_a)) ∧ (((Makoto.Seq.len x2_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_a)) → (((0 : Int) ≤ (Makoto.Seq.get x2_a w0)) ∧ ((Makoto.Seq.get x2_a w0) ≤ (255 : Int))))))) →
    (h20 : t3_0 = (x1_i + (1 : Int))) →
    (h21 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h22 : x2_i = t3_0) →
    (h23 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →
    (h24 : x2_i ≤ (Makoto.Seq.len x2_a)) →
    (h25 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x2_a))) → ((Makoto.Seq.get x2_a b1_k) = (Makoto.Seq.get x0_a b1_k))) →
    ((0 : Int) ≤ ((Makoto.Seq.len x1_a) - x1_i)) ∧ (((Makoto.Seq.len x2_a) - x2_i) < ((Makoto.Seq.len x1_a) - x1_i))

def G14 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h5 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h8 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a b1_k) = (Makoto.Seq.get x0_a b1_k))) →
    (h9 : t0_0 = (Makoto.Seq.len x1_a)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    x1_i < (Makoto.Seq.len x1_a)

def G15 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (x0_x : Int) (x2_a : List Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h5 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h8 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a b1_k) = (Makoto.Seq.get x0_a b1_k))) →
    (h9 : t0_0 = (Makoto.Seq.len x1_a)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    (h13 : t2_0 = x1_i) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x1_a)) →
    (h16 : x0_x = (Makoto.Seq.get x1_a t2_0)) →
    (h17 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (255 : Int))) →
    (h18 : x2_a = (Makoto.Seq.update x1_a t2_0 x0_x)) →
    (h19 : ((0 : Int) ≤ (Makoto.Seq.len x2_a)) ∧ (((Makoto.Seq.len x2_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_a)) → (((0 : Int) ≤ (Makoto.Seq.get x2_a w0)) ∧ ((Makoto.Seq.get x2_a w0) ≤ (255 : Int))))))) →
    ((0 : Int) ≤ (x1_i + (1 : Int))) ∧ ((x1_i + (1 : Int)) ≤ (18446744073709551615 : Int))

def G16 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int))))))) →
    (h2 : x0_i = (0 : Int)) →
    (h3 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (255 : Int))))))) →
    (h5 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h6 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h7 : x1_i ≤ (Makoto.Seq.len x1_a)) →
    (h8 : ∀ b1_k : Int, (((0 : Int) ≤ b1_k) ∧ (b1_k < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a b1_k) = (Makoto.Seq.get x0_a b1_k))) →
    (h9 : t0_0 = (Makoto.Seq.len x1_a)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = false) →
    ∀ b0_k : Int, (((0 : Int) ≤ b0_k) ∧ (b0_k < (Makoto.Seq.len x1_a))) → ((Makoto.Seq.get x1_a b0_k) = (Makoto.Seq.get x0_a b0_k))

end MakotoPkg.Goals
