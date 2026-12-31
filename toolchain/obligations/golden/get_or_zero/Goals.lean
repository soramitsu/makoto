import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (r0 : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ r0) ∧ (r0 ≤ (4294967295 : Int))) →
    (h4 : x0_i < (Makoto.Seq.len x0_a)) →
    ((0 : Int) ≤ x0_i) ∧ (x0_i < (Makoto.Seq.len x0_a))

def G2 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (t0_0 : Int) (t1_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h3 : t0_0 = (Makoto.Seq.len x0_a)) →
    (h4 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h5 : t1_0 = (decide (x0_i < t0_0))) →
    (h6 : t1_0 = true) →
    x0_i < (Makoto.Seq.len x0_a)

def G3 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h3 : t0_0 = (Makoto.Seq.len x0_a)) →
    (h4 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h5 : t1_0 = (decide (x0_i < t0_0))) →
    (h6 : t1_0 = true) →
    (h7 : t2_0 = x0_i) →
    (h8 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h9 : t2_0 < (Makoto.Seq.len x0_a)) →
    (h10 : t3_0 = (Makoto.Seq.get x0_a t2_0)) →
    (h11 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (4294967295 : Int))) →
    (x0_i < (Makoto.Seq.len x0_a)) → (t3_0 = (Makoto.Seq.get x0_a x0_i))

def G4 : Prop :=
  ∀ (x0_a : List Int) (x0_i : Int) (t0_0 : Int) (t1_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h3 : t0_0 = (Makoto.Seq.len x0_a)) →
    (h4 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h5 : t1_0 = (decide (x0_i < t0_0))) →
    (h6 : t1_0 = false) →
    (x0_i < (Makoto.Seq.len x0_a)) → ((0 : Int) = (Makoto.Seq.get x0_a x0_i))

end MakotoPkg.Goals
