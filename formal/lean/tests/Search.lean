import Makoto.Proof.Auto

namespace MakotoPkg

noncomputable section

def m_search.sf_sorted (x0_a : List Int) : Prop :=
  ∀ b0_i : Int, ∀ b1_j : Int, (((0 : Int) ≤ b0_i) ∧ ((b0_i ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a)))) → ((Makoto.Seq.get x0_a b0_i) ≤ (Makoto.Seq.get x0_a b1_j))

end

namespace Goals

def G1 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (x0_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_search.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : x0_hi = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h8 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x0_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))

def G20 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Int) (x0_mid : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_search.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : x0_hi = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h8 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h9 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x0_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x1_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x1_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h14 : t0_0 = (decide (x1_lo < x1_hi))) →
    (h15 : t0_0 = true) →
    (h16 : t1_0 = (x1_hi - x1_lo)) →
    (h17 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t2_0 = (t1_0 / (2 : Int))) →
    (h19 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h20 : x0_mid = (x1_lo + t2_0)) →
    (h21 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    x0_mid < (Makoto.Seq.len x0_data)

def G21 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_search.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : x0_hi = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h8 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h9 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x0_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x1_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x1_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h14 : t0_0 = (decide (x1_lo < x1_hi))) →
    (h15 : t0_0 = true) →
    (h16 : t1_0 = (x1_hi - x1_lo)) →
    (h17 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t2_0 = (t1_0 / (2 : Int))) →
    (h19 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    ((0 : Int) ≤ (x1_lo + t2_0)) ∧ ((x1_lo + t2_0) ≤ (18446744073709551615 : Int))

def G23 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Int) (x0_mid : Int) (t3_0 : Int) (t4_0 : Int) (t5_0 : Bool) (t6_0 : Int) (x2_lo : Int) (b4_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_search.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : x0_hi = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h8 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h9 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x0_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x1_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x1_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h14 : t0_0 = (decide (x1_lo < x1_hi))) →
    (h15 : t0_0 = true) →
    (h16 : t1_0 = (x1_hi - x1_lo)) →
    (h17 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t2_0 = (t1_0 / (2 : Int))) →
    (h19 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h20 : x0_mid = (x1_lo + t2_0)) →
    (h21 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h22 : t3_0 = x0_mid) →
    (h23 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h24 : t3_0 < (Makoto.Seq.len x0_data)) →
    (h25 : t4_0 = (Makoto.Seq.get x0_data t3_0)) →
    (h26 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (4294967295 : Int))) →
    (h27 : t5_0 = (decide (t4_0 < x0_target))) →
    (h28 : t5_0 = true) →
    (h29 : t6_0 = (x0_mid + (1 : Int))) →
    (h30 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int))) →
    (h31 : x2_lo = t6_0) →
    (h32 : ((0 : Int) ≤ x2_lo) ∧ (x2_lo ≤ (18446744073709551615 : Int))) →
    (h33 : ((0 : Int) ≤ b4_i) ∧ (b4_i < x2_lo)) →
    (Makoto.Seq.get x0_data b4_i) < x0_target

def G24 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Int) (x0_mid : Int) (t3_0 : Int) (t4_0 : Int) (t5_0 : Bool) (t6_0 : Int) (x2_lo : Int) (t7_0 : Bool) (x2_hi : Int) (x3_lo : Int) (x3_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_search.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : x0_hi = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h8 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h9 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x0_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x1_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x1_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h14 : t0_0 = (decide (x1_lo < x1_hi))) →
    (h15 : t0_0 = true) →
    (h16 : t1_0 = (x1_hi - x1_lo)) →
    (h17 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t2_0 = (t1_0 / (2 : Int))) →
    (h19 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h20 : x0_mid = (x1_lo + t2_0)) →
    (h21 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h22 : t3_0 = x0_mid) →
    (h23 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h24 : t3_0 < (Makoto.Seq.len x0_data)) →
    (h25 : t4_0 = (Makoto.Seq.get x0_data t3_0)) →
    (h26 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (4294967295 : Int))) →
    (h27 : t5_0 = (decide (t4_0 < x0_target))) →
    (h28 : (t5_0 = true) ∨ (t5_0 = false)) →
    (h29 : (t5_0 = true) → (t6_0 = (x0_mid + (1 : Int)))) →
    (h30 : (t5_0 = true) → (((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int)))) →
    (h31 : (t5_0 = true) → (x2_lo = t6_0)) →
    (h32 : (t5_0 = true) → (((0 : Int) ≤ x2_lo) ∧ (x2_lo ≤ (18446744073709551615 : Int)))) →
    (h33 : (t5_0 = true) → (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < x2_lo)) → ((Makoto.Seq.get x0_data b4_i) < x0_target))) →
    (h34 : (t5_0 = false) → (t7_0 = (decide (x0_target < t4_0)))) →
    (h35 : (t5_0 = false) → (t7_0 = true)) →
    (h36 : (t5_0 = false) → ((t7_0 = true) → (x2_hi = x0_mid))) →
    (h37 : (t5_0 = false) → ((t7_0 = true) → (((0 : Int) ≤ x2_hi) ∧ (x2_hi ≤ (18446744073709551615 : Int))))) →
    (h38 : (t5_0 = false) → ((t7_0 = true) → (∀ b5_i : Int, ((x2_hi ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b5_i))))) →
    (h39 : (t5_0 = true) → (x3_lo = x2_lo)) →
    (h40 : (t5_0 = false) → (x3_lo = x1_lo)) →
    (h41 : (t5_0 = true) → (x3_hi = x1_hi)) →
    (h42 : (t5_0 = false) → (x3_hi = x2_hi)) →
    (h43 : (x3_lo ≤ x3_hi) ∧ (x3_hi ≤ (Makoto.Seq.len x0_data))) →
    (h44 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x3_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x3_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    ((0 : Int) ≤ (x1_hi - x1_lo)) ∧ ((x3_hi - x3_lo) < (x1_hi - x1_lo))

def G25 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Int) (x0_mid : Int) (t3_0 : Int) (t4_0 : Int) (t5_0 : Bool) (t7_0 : Bool) (x2_hi : Int) (b5_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_search.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : x0_hi = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h8 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h9 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x0_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x1_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x1_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h14 : t0_0 = (decide (x1_lo < x1_hi))) →
    (h15 : t0_0 = true) →
    (h16 : t1_0 = (x1_hi - x1_lo)) →
    (h17 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t2_0 = (t1_0 / (2 : Int))) →
    (h19 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h20 : x0_mid = (x1_lo + t2_0)) →
    (h21 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h22 : t3_0 = x0_mid) →
    (h23 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h24 : t3_0 < (Makoto.Seq.len x0_data)) →
    (h25 : t4_0 = (Makoto.Seq.get x0_data t3_0)) →
    (h26 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (4294967295 : Int))) →
    (h27 : t5_0 = (decide (t4_0 < x0_target))) →
    (h28 : t5_0 = false) →
    (h29 : t7_0 = (decide (x0_target < t4_0))) →
    (h30 : t7_0 = true) →
    (h31 : x2_hi = x0_mid) →
    (h32 : ((0 : Int) ≤ x2_hi) ∧ (x2_hi ≤ (18446744073709551615 : Int))) →
    (h33 : (x2_hi ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len x0_data))) →
    x0_target < (Makoto.Seq.get x0_data b5_i)

def G26 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Int) (x0_mid : Int) (t3_0 : Int) (t4_0 : Int) (t5_0 : Bool) (t7_0 : Bool) (t8_0 : Option Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_search.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : x0_hi = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h8 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h9 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x0_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x1_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x1_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h14 : t0_0 = (decide (x1_lo < x1_hi))) →
    (h15 : t0_0 = true) →
    (h16 : t1_0 = (x1_hi - x1_lo)) →
    (h17 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t2_0 = (t1_0 / (2 : Int))) →
    (h19 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h20 : x0_mid = (x1_lo + t2_0)) →
    (h21 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h22 : t3_0 = x0_mid) →
    (h23 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h24 : t3_0 < (Makoto.Seq.len x0_data)) →
    (h25 : t4_0 = (Makoto.Seq.get x0_data t3_0)) →
    (h26 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (4294967295 : Int))) →
    (h27 : t5_0 = (decide (t4_0 < x0_target))) →
    (h28 : t5_0 = false) →
    (h29 : t7_0 = (decide (x0_target < t4_0))) →
    (h30 : t7_0 = false) →
    (h31 : t8_0 = (some x0_mid)) →
    (h32 : ∀ w0 : Int, (t8_0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    match t8_0 with | some b2_k => (((0 : Int) ≤ b2_k) ∧ ((b2_k < (Makoto.Seq.len x0_data)) ∧ ((Makoto.Seq.get x0_data b2_k) = x0_target))) | none => (∀ b3_i : Int, (((0 : Int) ≤ b3_i) ∧ (b3_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b3_i) ≠ x0_target))

def G27 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t0_0 : Bool) (t9_0 : Option Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_search.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : x0_hi = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h8 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h9 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x0_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x1_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x1_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h14 : t0_0 = (decide (x1_lo < x1_hi))) →
    (h15 : t0_0 = false) →
    (h16 : t9_0 = (none : Option Int)) →
    (h17 : ∀ w0 : Int, (t9_0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    match t9_0 with | some b2_k => (((0 : Int) ≤ b2_k) ∧ ((b2_k < (Makoto.Seq.len x0_data)) ∧ ((Makoto.Seq.get x0_data b2_k) = x0_target))) | none => (∀ b3_i : Int, (((0 : Int) ≤ b3_i) ∧ (b3_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b3_i) ≠ x0_target))

def G28 : Prop :=
  match (some (1 : Int)) with | some b2_k => (((0 : Int) ≤ b2_k) ∧ ((b2_k < (Makoto.Seq.len ([(3 : Int), (3 : Int), (7 : Int)] : List Int))) ∧ ((Makoto.Seq.get ([(3 : Int), (3 : Int), (7 : Int)] : List Int) b2_k) = (3 : Int)))) | none => (∀ b3_i : Int, (((0 : Int) ≤ b3_i) ∧ (b3_i < (Makoto.Seq.len ([(3 : Int), (3 : Int), (7 : Int)] : List Int)))) → ((Makoto.Seq.get ([(3 : Int), (3 : Int), (7 : Int)] : List Int) b3_i) ≠ (3 : Int)))

def G29 : Prop :=
  ¬ (match (some (2 : Int)) with | some b2_k => (((0 : Int) ≤ b2_k) ∧ ((b2_k < (Makoto.Seq.len ([(3 : Int), (3 : Int), (7 : Int)] : List Int))) ∧ ((Makoto.Seq.get ([(3 : Int), (3 : Int), (7 : Int)] : List Int) b2_k) = (3 : Int)))) | none => (∀ b3_i : Int, (((0 : Int) ≤ b3_i) ∧ (b3_i < (Makoto.Seq.len ([(3 : Int), (3 : Int), (7 : Int)] : List Int)))) → ((Makoto.Seq.get ([(3 : Int), (3 : Int), (7 : Int)] : List Int) b3_i) ≠ (3 : Int))))

def G30 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Int) (x0_mid : Int) (t3_0 : Int) (t4_0 : Int) (t5_0 : Bool) (x2_lo : Int) (t6_0 : Bool) (x2_hi : Int) (x3_lo : Int) (x3_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_search.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : x0_hi = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h8 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h9 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x0_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x1_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x1_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h14 : t0_0 = (decide (x1_lo < x1_hi))) →
    (h15 : t0_0 = true) →
    (h16 : t1_0 = (x1_hi - x1_lo)) →
    (h17 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t2_0 = (t1_0 / (2 : Int))) →
    (h19 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h20 : x0_mid = (x1_lo + t2_0)) →
    (h21 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h22 : t3_0 = x0_mid) →
    (h23 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h24 : t3_0 < (Makoto.Seq.len x0_data)) →
    (h25 : t4_0 = (Makoto.Seq.get x0_data t3_0)) →
    (h26 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (4294967295 : Int))) →
    (h27 : t5_0 = (decide (t4_0 < x0_target))) →
    (h28 : (t5_0 = true) ∨ (t5_0 = false)) →
    (h29 : (t5_0 = true) → (x2_lo = x0_mid)) →
    (h30 : (t5_0 = true) → (((0 : Int) ≤ x2_lo) ∧ (x2_lo ≤ (18446744073709551615 : Int)))) →
    (h31 : (t5_0 = true) → (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < x2_lo)) → ((Makoto.Seq.get x0_data b4_i) < x0_target))) →
    (h32 : (t5_0 = false) → (t6_0 = (decide (x0_target < t4_0)))) →
    (h33 : (t5_0 = false) → (t6_0 = true)) →
    (h34 : (t5_0 = false) → ((t6_0 = true) → (x2_hi = x0_mid))) →
    (h35 : (t5_0 = false) → ((t6_0 = true) → (((0 : Int) ≤ x2_hi) ∧ (x2_hi ≤ (18446744073709551615 : Int))))) →
    (h36 : (t5_0 = false) → ((t6_0 = true) → (∀ b5_i : Int, ((x2_hi ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b5_i))))) →
    (h37 : (t5_0 = true) → (x3_lo = x2_lo)) →
    (h38 : (t5_0 = false) → (x3_lo = x1_lo)) →
    (h39 : (t5_0 = true) → (x3_hi = x1_hi)) →
    (h40 : (t5_0 = false) → (x3_hi = x2_hi)) →
    (h41 : (x3_lo ≤ x3_hi) ∧ (x3_hi ≤ (Makoto.Seq.len x0_data))) →
    (h42 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x3_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x3_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    ((0 : Int) ≤ (x1_hi - x1_lo)) ∧ ((x3_hi - x3_lo) < (x1_hi - x1_lo))

def G31 : Prop :=
  match (none : Option Int) with | some b2_k => (((0 : Int) ≤ b2_k) ∧ ((b2_k < (Makoto.Seq.len ([] : List Int))) ∧ ((Makoto.Seq.get ([] : List Int) b2_k) = (17 : Int)))) | none => (∀ b3_i : Int, (((0 : Int) ≤ b3_i) ∧ (b3_i < (Makoto.Seq.len ([] : List Int)))) → ((Makoto.Seq.get ([] : List Int) b3_i) ≠ (17 : Int)))

def G32 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Int) (x0_mid : Int) (t3_0 : Int) (t4_0 : Int) (t5_0 : Bool) (t6_0 : Int) (x2_lo : Int) (t7_0 : Bool) (x2_hi : Int) (x3_lo : Int) (x3_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_search.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : x0_hi = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h8 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h9 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x0_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x0_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x1_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x1_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))) →
    (h14 : t0_0 = (decide (x1_lo < x1_hi))) →
    (h15 : t0_0 = true) →
    (h16 : t1_0 = (x1_hi - x1_lo)) →
    (h17 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t2_0 = (t1_0 / (2 : Int))) →
    (h19 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h20 : x0_mid = (x1_lo + t2_0)) →
    (h21 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h22 : t3_0 = x0_mid) →
    (h23 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h24 : t3_0 < (Makoto.Seq.len x0_data)) →
    (h25 : t4_0 = (Makoto.Seq.get x0_data t3_0)) →
    (h26 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (4294967295 : Int))) →
    (h27 : t5_0 = (decide (t4_0 < x0_target))) →
    (h28 : (t5_0 = true) ∨ (t5_0 = false)) →
    (h29 : (t5_0 = true) → (t6_0 = (x0_mid + (1 : Int)))) →
    (h30 : (t5_0 = true) → (((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int)))) →
    (h31 : (t5_0 = true) → (x2_lo = t6_0)) →
    (h32 : (t5_0 = true) → (((0 : Int) ≤ x2_lo) ∧ (x2_lo ≤ (18446744073709551615 : Int)))) →
    (h33 : (t5_0 = true) → (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < x2_lo)) → ((Makoto.Seq.get x0_data b4_i) < x0_target))) →
    (h34 : (t5_0 = false) → (t7_0 = (decide (x0_target < t4_0)))) →
    (h35 : (t5_0 = false) → (t7_0 = true)) →
    (h36 : (t5_0 = false) → ((t7_0 = true) → (x2_hi = x0_mid))) →
    (h37 : (t5_0 = false) → ((t7_0 = true) → (((0 : Int) ≤ x2_hi) ∧ (x2_hi ≤ (18446744073709551615 : Int))))) →
    (h38 : (t5_0 = false) → ((t7_0 = true) → (∀ b5_i : Int, ((x2_hi ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b5_i))))) →
    (h39 : (t5_0 = true) → (x3_lo = x2_lo)) →
    (h40 : (t5_0 = false) → (x3_lo = x1_lo)) →
    (h41 : (t5_0 = true) → (x3_hi = x1_hi)) →
    (h42 : (t5_0 = false) → (x3_hi = x2_hi)) →
    (h43 : (x3_lo ≤ x3_hi) ∧ (x3_hi ≤ (Makoto.Seq.len x0_data))) →
    (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < x3_lo)) → ((Makoto.Seq.get x0_data b0_i) < x0_target)) ∧ (∀ b1_i : Int, ((x3_hi ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → (x0_target < (Makoto.Seq.get x0_data b1_i)))

end Goals
end MakotoPkg

namespace SearchEvidence

open MakotoPkg.Goals

-- Automatic proofs

theorem entry : G1 := by unfold G1; ukehi_auto

theorem nonePost : G27 := by unfold G27; ukehi_auto

theorem midpointOverflow : G21 := by unfold G21; ukehi_auto

theorem midpointBounds : G20 := by unfold G20; ukehi_auto

theorem lowerPreserved : G23 := by unfold G23; ukehi_auto

theorem somePost : G26 := by unfold G26; ukehi_auto

theorem upperPreserved : G25 := by unfold G25; ukehi_auto

theorem decreases : G24 := by unfold G24; ukehi_auto

theorem joinedInvariants : G32 := by unfold G32; ukehi_auto

theorem duplicateMatch : G28 := by unfold G28; ukehi_auto

theorem wrongIndex : G29 := by unfold G29; ukehi_auto

theorem emptySlice : G31 := by unfold G31; ukehi_auto

-- Rejected mutation

theorem rejectStalled : ¬ G30 := by
  fail_if_success have : G30 := by unfold G30; ukehi_auto
  intro claimed
  have impossible : (0 : Int) ≤ 1 - 0 ∧ (1 : Int) - 0 < 1 - 0 := by
    apply claimed [0] 1 0 1 0 1 true 1 0 0 0 0 true 0 false 0 0 1
    all_goals first | decide | (simp [MakotoPkg.m_search.sf_sorted, makoto_seq] <;> intros <;> split at * <;> omega) | (simp [MakotoPkg.m_search.sf_sorted, makoto_seq] <;> intros <;> omega)
  omega

end SearchEvidence
