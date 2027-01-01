import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (b0_i : Int),
    True

def G2 : Prop :=
  ∀ (b0_i : Int),
    ∀ z0 : Int, b0_i = z0

end MakotoPkg.Goals
