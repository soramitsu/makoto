import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_n : Int),
    (h1 : ¬(x0_n ≤ (0 : Int))) →
    ((0 : Int) ≤ x0_n) ∧ (x0_n < x0_n)

def G2 : Prop :=
  ∀ (x0_n : Int),
    (h1 : ¬(x0_n ≤ (0 : Int))) →
    (h2 : True) →
    ((0 : Int) ≤ x0_n) ∧ ((x0_n - (1 : Int)) < x0_n)

end MakotoPkg.Goals
