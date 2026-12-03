import Makoto.Proof.Auto

namespace MakotoPkg

namespace Goals

def G1 : Prop :=
  ∀ (x0_a : List Int) (x0_lo : Int) (x0_hi : Int) (x0_v : Int) (x0_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h5 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_a))) →
    (h6 : x0_i = x0_lo) →
    (h7 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h8 : (Makoto.Seq.len x0_a) = (Makoto.Seq.len x0_a)) →
    (h9 : (x0_lo ≤ x0_i) ∧ (x0_i ≤ x0_hi)) →
    ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x0_a))) → ((((x0_lo ≤ b0_j) ∧ (b0_j < x0_i)) → ((Makoto.Seq.get x0_a b0_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b0_j) ∧ (b0_j < x0_i))) → ((Makoto.Seq.get x0_a b0_j) = (Makoto.Seq.get x0_a b0_j))))

def G2 : Prop :=
  ∀ (x0_a : List Int) (x0_lo : Int) (x0_hi : Int) (x0_v : Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h5 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_a))) →
    (h6 : x0_i = x0_lo) →
    (h7 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h8 : (Makoto.Seq.len x0_a) = (Makoto.Seq.len x0_a)) →
    (h9 : (x0_lo ≤ x0_i) ∧ (x0_i ≤ x0_hi)) →
    (h10 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x0_a))) → ((((x0_lo ≤ b0_j) ∧ (b0_j < x0_i)) → ((Makoto.Seq.get x0_a b0_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b0_j) ∧ (b0_j < x0_i))) → ((Makoto.Seq.get x0_a b0_j) = (Makoto.Seq.get x0_a b0_j))))) →
    (h11 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (4294967295 : Int))))))) →
    (h12 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h13 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h14 : (x0_lo ≤ x1_i) ∧ (x1_i ≤ x0_hi)) →
    (h15 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x1_a))) → ((((x0_lo ≤ b0_j) ∧ (b0_j < x1_i)) → ((Makoto.Seq.get x1_a b0_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b0_j) ∧ (b0_j < x1_i))) → ((Makoto.Seq.get x1_a b0_j) = (Makoto.Seq.get x0_a b0_j))))) →
    (h16 : t0_0 = (decide (x1_i < x0_hi))) →
    (h17 : t0_0 = true) →
    x1_i < (Makoto.Seq.len x1_a)

def G3 : Prop :=
  ∀ (x0_a : List Int) (x0_lo : Int) (x0_hi : Int) (x0_v : Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Bool) (t1_0 : Int) (x2_a : List Int) (t2_0 : Int) (x2_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h5 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_a))) →
    (h6 : x0_i = x0_lo) →
    (h7 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h8 : (Makoto.Seq.len x0_a) = (Makoto.Seq.len x0_a)) →
    (h9 : (x0_lo ≤ x0_i) ∧ (x0_i ≤ x0_hi)) →
    (h10 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x0_a))) → ((((x0_lo ≤ b0_j) ∧ (b0_j < x0_i)) → ((Makoto.Seq.get x0_a b0_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b0_j) ∧ (b0_j < x0_i))) → ((Makoto.Seq.get x0_a b0_j) = (Makoto.Seq.get x0_a b0_j))))) →
    (h11 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (4294967295 : Int))))))) →
    (h12 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h13 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h14 : (x0_lo ≤ x1_i) ∧ (x1_i ≤ x0_hi)) →
    (h15 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x1_a))) → ((((x0_lo ≤ b0_j) ∧ (b0_j < x1_i)) → ((Makoto.Seq.get x1_a b0_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b0_j) ∧ (b0_j < x1_i))) → ((Makoto.Seq.get x1_a b0_j) = (Makoto.Seq.get x0_a b0_j))))) →
    (h16 : t0_0 = (decide (x1_i < x0_hi))) →
    (h17 : t0_0 = true) →
    (h18 : t1_0 = x1_i) →
    (h19 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h20 : t1_0 < (Makoto.Seq.len x1_a)) →
    (h21 : x2_a = (Makoto.Seq.update x1_a t1_0 x0_v)) →
    (h22 : ((0 : Int) ≤ (Makoto.Seq.len x2_a)) ∧ (((Makoto.Seq.len x2_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_a)) → (((0 : Int) ≤ (Makoto.Seq.get x2_a w0)) ∧ ((Makoto.Seq.get x2_a w0) ≤ (4294967295 : Int))))))) →
    (h23 : t2_0 = (x1_i + (1 : Int))) →
    (h24 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h25 : x2_i = t2_0) →
    (h26 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →
    (h27 : (Makoto.Seq.len x2_a) = (Makoto.Seq.len x0_a)) →
    (h28 : (x0_lo ≤ x2_i) ∧ (x2_i ≤ x0_hi)) →
    ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x2_a))) → ((((x0_lo ≤ b0_j) ∧ (b0_j < x2_i)) → ((Makoto.Seq.get x2_a b0_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b0_j) ∧ (b0_j < x2_i))) → ((Makoto.Seq.get x2_a b0_j) = (Makoto.Seq.get x0_a b0_j))))

def G4 : Prop :=
  ∀ (x0_a : List Int) (x0_lo : Int) (x0_hi : Int) (x0_v : Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h5 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_a))) →
    (h6 : x0_i = x0_lo) →
    (h7 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h8 : (Makoto.Seq.len x0_a) = (Makoto.Seq.len x0_a)) →
    (h9 : (x0_lo ≤ x0_i) ∧ (x0_i ≤ x0_hi)) →
    (h10 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x0_a))) → ((((x0_lo ≤ b0_j) ∧ (b0_j < x0_i)) → ((Makoto.Seq.get x0_a b0_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b0_j) ∧ (b0_j < x0_i))) → ((Makoto.Seq.get x0_a b0_j) = (Makoto.Seq.get x0_a b0_j))))) →
    (h11 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (4294967295 : Int))))))) →
    (h12 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h13 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h14 : (x0_lo ≤ x1_i) ∧ (x1_i ≤ x0_hi)) →
    (h15 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x1_a))) → ((((x0_lo ≤ b0_j) ∧ (b0_j < x1_i)) → ((Makoto.Seq.get x1_a b0_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b0_j) ∧ (b0_j < x1_i))) → ((Makoto.Seq.get x1_a b0_j) = (Makoto.Seq.get x0_a b0_j))))) →
    (h16 : t0_0 = (decide (x1_i < x0_hi))) →
    (h17 : t0_0 = false) →
    ∀ b1_j : Int, (((0 : Int) ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x1_a))) → ((((x0_lo ≤ b1_j) ∧ (b1_j < x0_hi)) → ((Makoto.Seq.get x1_a b1_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b1_j) ∧ (b1_j < x0_hi))) → ((Makoto.Seq.get x1_a b1_j) = (Makoto.Seq.get x0_a b1_j))))

def G5 : Prop :=
  ∀ (x0_a : List Int) (x0_lo : Int) (x0_hi : Int) (x0_v : Int) (x0_i : Int) (x1_a : List Int) (x1_i : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ (((Makoto.Seq.len x0_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h5 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_a))) →
    (h6 : x0_i = x0_lo) →
    (h7 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h8 : (Makoto.Seq.len x0_a) = (Makoto.Seq.len x0_a)) →
    (h9 : (x0_lo ≤ x0_i) ∧ (x0_i ≤ x0_hi)) →
    (h10 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x0_a))) → ((((x0_lo ≤ b0_j) ∧ (b0_j < x0_i)) → ((Makoto.Seq.get x0_a b0_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b0_j) ∧ (b0_j < x0_i))) → ((Makoto.Seq.get x0_a b0_j) = (Makoto.Seq.get x0_a b0_j))))) →
    (h11 : ((0 : Int) ≤ (Makoto.Seq.len x1_a)) ∧ (((Makoto.Seq.len x1_a) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_a)) → (((0 : Int) ≤ (Makoto.Seq.get x1_a w0)) ∧ ((Makoto.Seq.get x1_a w0) ≤ (4294967295 : Int))))))) →
    (h12 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h13 : (Makoto.Seq.len x1_a) = (Makoto.Seq.len x0_a)) →
    (h14 : (x0_lo ≤ x1_i) ∧ (x1_i ≤ x0_hi)) →
    (h15 : ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len x1_a))) → ((((x0_lo ≤ b0_j) ∧ (b0_j < x1_i)) → ((Makoto.Seq.get x1_a b0_j) = x0_v)) ∧ ((¬ ((x0_lo ≤ b0_j) ∧ (b0_j < x1_i))) → ((Makoto.Seq.get x1_a b0_j) = (Makoto.Seq.get x0_a b0_j))))) →
    (h16 : t0_0 = (decide (x1_i ≤ x0_hi))) →
    (h17 : t0_0 = true) →
    x1_i < (Makoto.Seq.len x1_a)

def G6 : Prop :=
  (((0 : Int) ≤ (Makoto.Seq.len ([] : List Int))) ∧ (((Makoto.Seq.len ([] : List Int)) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len ([] : List Int))) → (((0 : Int) ≤ (Makoto.Seq.get ([] : List Int) w0)) ∧ ((Makoto.Seq.get ([] : List Int) w0) ≤ (4294967295 : Int))))))) ∧ ((((0 : Int) ≤ (0 : Int)) ∧ ((0 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (0 : Int)) ∧ ((0 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (7 : Int)) ∧ ((7 : Int) ≤ (4294967295 : Int))) ∧ ((((0 : Int) ≤ (Makoto.Seq.len ([] : List Int))) ∧ (((Makoto.Seq.len ([] : List Int)) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len ([] : List Int))) → (((0 : Int) ≤ (Makoto.Seq.get ([] : List Int) w0)) ∧ ((Makoto.Seq.get ([] : List Int) w0) ≤ (4294967295 : Int))))))) ∧ ((Makoto.Seq.len ([] : List Int)) = (Makoto.Seq.len ([] : List Int)))))))

def G7 : Prop :=
  ((0 : Int) ≤ (0 : Int)) ∧ ((0 : Int) ≤ (Makoto.Seq.len ([] : List Int)))

def G8 : Prop :=
  ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len ([] : List Int)))) → (((((0 : Int) ≤ b0_j) ∧ (b0_j < (0 : Int))) → ((Makoto.Seq.get ([] : List Int) b0_j) = (7 : Int))) ∧ ((¬ (((0 : Int) ≤ b0_j) ∧ (b0_j < (0 : Int)))) → ((Makoto.Seq.get ([] : List Int) b0_j) = (Makoto.Seq.get ([] : List Int) b0_j))))

def G9 : Prop :=
  (((0 : Int) ≤ (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int))) ∧ (((Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int)) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int))) → (((0 : Int) ≤ (Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) w0)) ∧ ((Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) w0) ≤ (4294967295 : Int))))))) ∧ ((((0 : Int) ≤ (1 : Int)) ∧ ((1 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (2 : Int)) ∧ ((2 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (7 : Int)) ∧ ((7 : Int) ≤ (4294967295 : Int))) ∧ ((((0 : Int) ≤ (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int))) ∧ (((Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int)) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int))) → (((0 : Int) ≤ (Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) w0)) ∧ ((Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) w0) ≤ (4294967295 : Int))))))) ∧ ((Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int)) = (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int)))))))

def G10 : Prop :=
  ((1 : Int) ≤ (2 : Int)) ∧ ((2 : Int) ≤ (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int)))

def G11 : Prop :=
  ¬ (∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int)))) → (((((1 : Int) ≤ b0_j) ∧ (b0_j < (2 : Int))) → ((Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) b0_j) = (7 : Int))) ∧ ((¬ (((1 : Int) ≤ b0_j) ∧ (b0_j < (2 : Int)))) → ((Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) b0_j) = (Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) b0_j)))))

def G12 : Prop :=
  (((0 : Int) ≤ (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int))) ∧ (((Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int)) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int))) → (((0 : Int) ≤ (Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) w0)) ∧ ((Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) w0) ≤ (4294967295 : Int))))))) ∧ ((((0 : Int) ≤ (1 : Int)) ∧ ((1 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (2 : Int)) ∧ ((2 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (7 : Int)) ∧ ((7 : Int) ≤ (4294967295 : Int))) ∧ ((((0 : Int) ≤ (Makoto.Seq.len ([(1 : Int), (7 : Int)] : List Int))) ∧ (((Makoto.Seq.len ([(1 : Int), (7 : Int)] : List Int)) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len ([(1 : Int), (7 : Int)] : List Int))) → (((0 : Int) ≤ (Makoto.Seq.get ([(1 : Int), (7 : Int)] : List Int) w0)) ∧ ((Makoto.Seq.get ([(1 : Int), (7 : Int)] : List Int) w0) ≤ (4294967295 : Int))))))) ∧ ((Makoto.Seq.len ([(1 : Int), (7 : Int)] : List Int)) = (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int)))))))

def G13 : Prop :=
  ((1 : Int) ≤ (2 : Int)) ∧ ((2 : Int) ≤ (Makoto.Seq.len ([(1 : Int), (2 : Int)] : List Int)))

def G14 : Prop :=
  ∀ b0_j : Int, (((0 : Int) ≤ b0_j) ∧ (b0_j < (Makoto.Seq.len ([(1 : Int), (7 : Int)] : List Int)))) → (((((1 : Int) ≤ b0_j) ∧ (b0_j < (2 : Int))) → ((Makoto.Seq.get ([(1 : Int), (7 : Int)] : List Int) b0_j) = (7 : Int))) ∧ ((¬ (((1 : Int) ≤ b0_j) ∧ (b0_j < (2 : Int)))) → ((Makoto.Seq.get ([(1 : Int), (7 : Int)] : List Int) b0_j) = (Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) b0_j))))

end Goals
end MakotoPkg

namespace FillEvidence

open MakotoPkg.Goals

-- Automatic proofs

theorem entry : G1 := by unfold G1; ukehi_auto

theorem post : G4 := by unfold G4; ukehi_auto

theorem bounds : G2 := by unfold G2; ukehi_auto

theorem preserve : G3 := by unfold G3; ukehi_auto

theorem emptyRangeWf : G6 := by unfold G6; ukehi_auto

theorem emptyRangePrecondition : G7 := by unfold G7; ukehi_auto

theorem emptyRange : G8 := by unfold G8; ukehi_auto

theorem missedLastWf : G9 := by unfold G9; ukehi_auto

theorem missedLastPrecondition : G10 := by unfold G10; ukehi_auto

theorem endingAtLenWf : G12 := by unfold G12; ukehi_auto

theorem endingAtLenPrecondition : G13 := by unfold G13; ukehi_auto

theorem endingAtLen : G14 := by unfold G14; ukehi_auto

-- Explicit proofs

theorem missedLastElement : G11 := by
  unfold G11
  intro h
  exact (by decide : (2 : Int) ≠ 7) ((h 1 (by decide)).1 (by decide))

-- The portfolio instantiates the quantified hypothesis at both cells of the literal.
theorem missedLastElementAuto : G11 := by unfold G11; ukehi_auto

-- Rejected mutation

theorem rejectExtraWrite : ¬ G5 := by
  fail_if_success have : G5 := by unfold G5; ukehi_auto
  intro claimed
  have impossible : (0 : Int) < Makoto.Seq.len ([] : List Int) := by
    apply claimed [] 0 0 7 0 [] 0 true
    all_goals first | decide | (simp [Makoto.Seq.len, Makoto.Seq.get] <;> omega)
  exact (by decide : ¬ ((0 : Int) < Makoto.Seq.len ([] : List Int))) impossible

end FillEvidence
