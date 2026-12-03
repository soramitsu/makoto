import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_n : Int) (b0_i : Int),
    (h1 : (0 : Int) ≤ x0_n) →
    (h2 : x0_n > (0 : Int)) →
    (h3 : ((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)) →
    (0 : Int) ≤ b0_i

def G2 : Prop :=
  ∀ (x0_n : Int) (b0_i : Int),
    (h1 : (0 : Int) ≤ x0_n) →
    (h2 : x0_n > (0 : Int)) →
    (h3 : ((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)) →
    ((0 : Int) ≤ x0_n) ∧ (b0_i < x0_n)

end MakotoPkg.Goals
