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

def G5 : Prop :=
  ∀ (x0_s : List Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int))))) →
    (h2 : (Makoto.Seq.len x0_s) = (0 : Int)) →
    (MakotoPkg.m_ledger.sf_sum x0_s) = (0 : Int)

def G6 : Prop :=
  ∀ (x0_n : Int),
    (h1 : (0 : Int) ≤ x0_n) →
    (h2 : ((0 : Int) < x0_n) ∧ (x0_n ≤ (10 : Int))) →
    (MakotoPkg.m_math.sf_count x0_n) = ((1 : Int) + (MakotoPkg.m_math.sf_count (x0_n - (1 : Int))))

def G7 : Prop :=
  (Makoto.bxor (32 : Nat) false (255 : Int) (15 : Int)) = (240 : Int)

def G8 : Prop :=
  ((MakotoPkg.m_geo.sf_origin MakotoPkg.m_geo.T_Colour.v_Blue).f_x) = (0 : Int)

def G9 : Prop :=
  ∀ (x0_s : List Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int))))) →
    (h2 : ¬ ((Makoto.Seq.len x0_s) = (0 : Int))) →
    ((0 : Int) ≤ (Makoto.Seq.len x0_s)) ∧ ((Makoto.Seq.len (Makoto.Seq.subrange x0_s (0 : Int) ((Makoto.Seq.len x0_s) - (1 : Int)))) < (Makoto.Seq.len x0_s))

def G10 : Prop :=
  ∀ (x0_n : Int),
    (h1 : (0 : Int) ≤ x0_n) →
    (h2 : (0 : Int) < x0_n) →
    ((0 : Int) ≤ x0_n) ∧ ((x0_n - (1 : Int)) < x0_n)

def G11 : Prop :=
  ∀ (x0_i : Int) (x0_j : Int),
    (h1 : (0 : Int) ≤ x0_i) →
    (h2 : (0 : Int) ≤ x0_j) →
    (h3 : (0 : Int) < x0_j) →
    (((0 : Int) ≤ x0_i) ∧ ((x0_i + (0 : Int)) < x0_i)) ∨ (((x0_i + (0 : Int)) = x0_i) ∧ (((0 : Int) ≤ x0_j) ∧ ((x0_j - (1 : Int)) < x0_j)))

def G12 : Prop :=
  ∀ (x0_i : Int) (x0_j : Int),
    (h1 : (0 : Int) ≤ x0_i) →
    (h2 : (0 : Int) ≤ x0_j) →
    (h3 : ¬ ((0 : Int) < x0_j)) →
    (h4 : (0 : Int) < x0_i) →
    (((0 : Int) ≤ x0_i) ∧ ((x0_i - (1 : Int)) < x0_i)) ∨ (((x0_i - (1 : Int)) = x0_i) ∧ (((0 : Int) ≤ x0_j) ∧ ((3 : Int) < x0_j)))

def G13 : Prop :=
  ∀ (x0_n : Int),
    (h1 : ¬ (x0_n ≤ (0 : Int))) →
    ((0 : Int) ≤ x0_n) ∧ (x0_n < x0_n)

def G14 : Prop :=
  ∀ (x0_n : Int),
    (h1 : ¬ (x0_n ≤ (0 : Int))) →
    ((0 : Int) ≤ x0_n) ∧ ((x0_n - (1 : Int)) < x0_n)

def G15 : Prop :=
  ∀ (x0_n : Int),
    (h1 : ¬ (x0_n ≤ (0 : Int))) →
    ((0 : Int) ≤ x0_n) ∧ (x0_n < x0_n)

def G16 : Prop :=
  ∀ (x0_n : Int),
    (h1 : ¬ (x0_n ≤ (0 : Int))) →
    (h2 : True) →
    ((0 : Int) ≤ x0_n) ∧ ((x0_n - (1 : Int)) < x0_n)

def G17 : Prop :=
  ∀ (x0_n : Int),
    (h1 : (0 : Int) ≤ x0_n) →
    (h2 : ¬ (x0_n = (0 : Int))) →
    ((0 : Int) ≤ x0_n) ∧ ((x0_n - (1 : Int)) < x0_n)

def G18 : Prop :=
  ∀ (x0_n : Int),
    (h1 : (0 : Int) ≤ x0_n) →
    (h2 : ¬ (x0_n = (0 : Int))) →
    ((0 : Int) ≤ x0_n) ∧ ((x0_n - (1 : Int)) < x0_n)

def G19 : Prop :=
  ∀ (x0_n : Int),
    (h1 : (0 : Int) < x0_n) →
    ((0 : Int) ≤ x0_n) ∧ ((x0_n - (1 : Int)) < x0_n)

def G20 : Prop :=
  ∀ (x0_n : Int),
    (h1 : ¬ (x0_n ≤ (0 : Int))) →
    ((0 : Int) ≤ x0_n) ∧ ((x0_n - (1 : Int)) < x0_n)

def G21 : Prop :=
  ∀ (x0_n : Int),
    (h1 : (0 : Int) < x0_n) →
    ((0 : Int) ≤ x0_n) ∧ ((x0_n - (1 : Int)) < x0_n)

def G22 : Prop :=
  ∀ (x0_n : Int) (b0_i : Int),
    (h1 : ((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)) →
    ((0 : Int) ≤ x0_n) ∧ (b0_i < x0_n)

def G23 : Prop :=
  ∀ (x0_n : Int) (b0_i : Int),
    (h1 : ((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)) →
    ((0 : Int) ≤ x0_n) ∧ (b0_i < x0_n)

end MakotoPkg.Goals
