import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_s : List Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int))))) →
    (h2 : ¬((Makoto.Seq.len x0_s) = (0 : Int))) →
    ((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ ((Makoto.Seq.len x0_s) - (1 : Int))) ∧ (((Makoto.Seq.len x0_s) - (1 : Int)) ≤ (Makoto.Seq.len x0_s)))

def G2 : Prop :=
  ∀ (x0_s : List Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int))))) →
    (h2 : ¬((Makoto.Seq.len x0_s) = (0 : Int))) →
    ((0 : Int) ≤ ((Makoto.Seq.len x0_s) - (1 : Int))) ∧ (((Makoto.Seq.len x0_s) - (1 : Int)) < (Makoto.Seq.len x0_s))

def G3 : Prop :=
  ∀ (x0_s : List Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int))))) →
    (h2 : ¬((Makoto.Seq.len x0_s) = (0 : Int))) →
    ((0 : Int) ≤ (Makoto.Seq.len x0_s)) ∧ ((Makoto.Seq.len (Makoto.Seq.subrange x0_s (0 : Int) ((Makoto.Seq.len x0_s) - (1 : Int)))) < (Makoto.Seq.len x0_s))

end MakotoPkg.Goals
