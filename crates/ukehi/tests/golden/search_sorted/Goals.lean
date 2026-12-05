import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_a : List Int) (b0_i : Int) (b1_j : Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))) →
    (h2 : ((0 : Int) ≤ b0_i) ∧ ((b0_i ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a)))) →
    ((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))

def G2 : Prop :=
  ∀ (x0_a : List Int) (b0_i : Int) (b1_j : Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))) →
    (h2 : ((0 : Int) ≤ b0_i) ∧ ((b0_i ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a)))) →
    ((0 : Int) ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a))

end MakotoPkg.Goals
