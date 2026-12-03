import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_a : List Int) (b0_i : Int) (b1_j : Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))) →
    (h2 : ((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))) →
    (h3 : (b0_i ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a))) →
    ((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))

def G2 : Prop :=
  ∀ (x0_a : List Int) (b0_i : Int) (b1_j : Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_a)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int))))) →
    (h2 : ((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_a))) →
    (h3 : (b0_i ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a))) →
    ((0 : Int) ≤ b1_j) ∧ (b1_j < (Makoto.Seq.len x0_a))

def G3 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (r0 : Option Int) (b0_k : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : ∀ w0 : Int, (r0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h5 : (Option.isSome r0) = true) →
    (h6 : r0 = (some b0_k)) →
    (h7 : ((0 : Int) ≤ b0_k) ∧ (b0_k ≤ (18446744073709551615 : Int))) →
    (h8 : b0_k < (Makoto.Seq.len x0_data)) →
    ((0 : Int) ≤ b0_k) ∧ (b0_k < (Makoto.Seq.len x0_data))

def G4 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (r0 : Option Int) (b1_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : ∀ w0 : Int, (r0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h5 : (Option.isSome r0) = false) →
    (h6 : ((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) →
    ((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))

def G5 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))

def G6 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (b5_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h11 : ((0 : Int) ≤ b5_i) ∧ (b5_i < x0_lo)) →
    ((0 : Int) ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len x0_data))

def G7 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x0_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)

def G8 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (b6_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h11 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x0_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h12 : (x0_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) →
    ((0 : Int) ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))

def G9 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : (x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_data))) →
    (h11 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x0_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    ∀ b6_i : Int, ((x0_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)

def G10 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (b5_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) →
    ((0 : Int) ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len x0_data))

def G11 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (b6_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : (x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) →
    ((0 : Int) ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))

def G12 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int) (x0_mid : Int) (t4_0 : Int) (x0_v : Int) (t5_0 : Bool) (t6_0 : Int) (x2_lo : Int) (t7_0 : Bool) (x2_hi : Int) (x3_lo : Int) (x3_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h19 : t3_0 = (t2_0 / (2 : Int))) →
    (h20 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h21 : x0_mid = (x1_lo + t3_0)) →
    (h22 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h23 : t4_0 = x0_mid) →
    (h24 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h25 : t4_0 < (Makoto.Seq.len x0_data)) →
    (h26 : x0_v = (Makoto.Seq.get x0_data t4_0)) →
    (h27 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h28 : t5_0 = (decide (x0_v < x0_target))) →
    (h29 : (t5_0 = true) ∨ (t5_0 = false)) →
    (h30 : (t5_0 = true) → (t6_0 = (x0_mid + (1 : Int)))) →
    (h31 : (t5_0 = true) → (((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int)))) →
    (h32 : (t5_0 = true) → (x2_lo = t6_0)) →
    (h33 : (t5_0 = true) → (((0 : Int) ≤ x2_lo) ∧ (x2_lo ≤ (18446744073709551615 : Int)))) →
    (h34 : (t5_0 = false) → (t7_0 = (decide (x0_v > x0_target)))) →
    (h35 : (t5_0 = false) → (t7_0 = true)) →
    (h36 : (t5_0 = false) → ((t7_0 = true) → (x2_hi = x0_mid))) →
    (h37 : (t5_0 = false) → ((t7_0 = true) → (((0 : Int) ≤ x2_hi) ∧ (x2_hi ≤ (18446744073709551615 : Int))))) →
    (h38 : (t5_0 = true) → (x3_lo = x2_lo)) →
    (h39 : (t5_0 = false) → (x3_lo = x1_lo)) →
    (h40 : (t5_0 = true) → (x3_hi = x1_hi)) →
    (h41 : (t5_0 = false) → (x3_hi = x2_hi)) →
    (x3_lo ≤ x3_hi) ∧ (x3_hi ≤ (Makoto.Seq.len x0_data))

def G13 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int) (x0_mid : Int) (t4_0 : Int) (x0_v : Int) (t5_0 : Bool) (t6_0 : Int) (x2_lo : Int) (t7_0 : Bool) (x2_hi : Int) (x3_lo : Int) (x3_hi : Int) (b5_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ z0 : Int, (((0 : Int) ≤ z0) ∧ (z0 < x1_lo)) → ((Makoto.Seq.get x0_data z0) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h19 : t3_0 = (t2_0 / (2 : Int))) →
    (h20 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h21 : x0_mid = (x1_lo + t3_0)) →
    (h22 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h23 : t4_0 = x0_mid) →
    (h24 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h25 : t4_0 < (Makoto.Seq.len x0_data)) →
    (h26 : x0_v = (Makoto.Seq.get x0_data t4_0)) →
    (h27 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h28 : t5_0 = (decide (x0_v < x0_target))) →
    (h29 : (t5_0 = true) ∨ (t5_0 = false)) →
    (h30 : (t5_0 = true) → (t6_0 = (x0_mid + (1 : Int)))) →
    (h31 : (t5_0 = true) → (((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int)))) →
    (h32 : (t5_0 = true) → (x2_lo = t6_0)) →
    (h33 : (t5_0 = true) → (((0 : Int) ≤ x2_lo) ∧ (x2_lo ≤ (18446744073709551615 : Int)))) →
    (h34 : (t5_0 = false) → (t7_0 = (decide (x0_v > x0_target)))) →
    (h35 : (t5_0 = false) → (t7_0 = true)) →
    (h36 : (t5_0 = false) → ((t7_0 = true) → (x2_hi = x0_mid))) →
    (h37 : (t5_0 = false) → ((t7_0 = true) → (((0 : Int) ≤ x2_hi) ∧ (x2_hi ≤ (18446744073709551615 : Int))))) →
    (h38 : (t5_0 = true) → (x3_lo = x2_lo)) →
    (h39 : (t5_0 = false) → (x3_lo = x1_lo)) →
    (h40 : (t5_0 = true) → (x3_hi = x1_hi)) →
    (h41 : (t5_0 = false) → (x3_hi = x2_hi)) →
    (h42 : (x3_lo ≤ x3_hi) ∧ (x3_hi ≤ (Makoto.Seq.len x0_data))) →
    (h43 : ((0 : Int) ≤ b5_i) ∧ (b5_i < x3_lo)) →
    ((0 : Int) ≤ b5_i) ∧ (b5_i < (Makoto.Seq.len x0_data))

def G14 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int) (x0_mid : Int) (t4_0 : Int) (x0_v : Int) (t5_0 : Bool) (t6_0 : Int) (x2_lo : Int) (t7_0 : Bool) (x2_hi : Int) (x3_lo : Int) (x3_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h19 : t3_0 = (t2_0 / (2 : Int))) →
    (h20 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h21 : x0_mid = (x1_lo + t3_0)) →
    (h22 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h23 : t4_0 = x0_mid) →
    (h24 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h25 : t4_0 < (Makoto.Seq.len x0_data)) →
    (h26 : x0_v = (Makoto.Seq.get x0_data t4_0)) →
    (h27 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h28 : t5_0 = (decide (x0_v < x0_target))) →
    (h29 : (t5_0 = true) ∨ (t5_0 = false)) →
    (h30 : (t5_0 = true) → (t6_0 = (x0_mid + (1 : Int)))) →
    (h31 : (t5_0 = true) → (((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int)))) →
    (h32 : (t5_0 = true) → (x2_lo = t6_0)) →
    (h33 : (t5_0 = true) → (((0 : Int) ≤ x2_lo) ∧ (x2_lo ≤ (18446744073709551615 : Int)))) →
    (h34 : (t5_0 = false) → (t7_0 = (decide (x0_v > x0_target)))) →
    (h35 : (t5_0 = false) → (t7_0 = true)) →
    (h36 : (t5_0 = false) → ((t7_0 = true) → (x2_hi = x0_mid))) →
    (h37 : (t5_0 = false) → ((t7_0 = true) → (((0 : Int) ≤ x2_hi) ∧ (x2_hi ≤ (18446744073709551615 : Int))))) →
    (h38 : (t5_0 = true) → (x3_lo = x2_lo)) →
    (h39 : (t5_0 = false) → (x3_lo = x1_lo)) →
    (h40 : (t5_0 = true) → (x3_hi = x1_hi)) →
    (h41 : (t5_0 = false) → (x3_hi = x2_hi)) →
    (h42 : (x3_lo ≤ x3_hi) ∧ (x3_hi ≤ (Makoto.Seq.len x0_data))) →
    ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x3_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)

def G15 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int) (x0_mid : Int) (t4_0 : Int) (x0_v : Int) (t5_0 : Bool) (t6_0 : Int) (x2_lo : Int) (t7_0 : Bool) (x2_hi : Int) (x3_lo : Int) (x3_hi : Int) (b6_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ z0 : Int, ((x1_hi ≤ z0) ∧ (z0 < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data z0) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h19 : t3_0 = (t2_0 / (2 : Int))) →
    (h20 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h21 : x0_mid = (x1_lo + t3_0)) →
    (h22 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h23 : t4_0 = x0_mid) →
    (h24 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h25 : t4_0 < (Makoto.Seq.len x0_data)) →
    (h26 : x0_v = (Makoto.Seq.get x0_data t4_0)) →
    (h27 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h28 : t5_0 = (decide (x0_v < x0_target))) →
    (h29 : (t5_0 = true) ∨ (t5_0 = false)) →
    (h30 : (t5_0 = true) → (t6_0 = (x0_mid + (1 : Int)))) →
    (h31 : (t5_0 = true) → (((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int)))) →
    (h32 : (t5_0 = true) → (x2_lo = t6_0)) →
    (h33 : (t5_0 = true) → (((0 : Int) ≤ x2_lo) ∧ (x2_lo ≤ (18446744073709551615 : Int)))) →
    (h34 : (t5_0 = false) → (t7_0 = (decide (x0_v > x0_target)))) →
    (h35 : (t5_0 = false) → (t7_0 = true)) →
    (h36 : (t5_0 = false) → ((t7_0 = true) → (x2_hi = x0_mid))) →
    (h37 : (t5_0 = false) → ((t7_0 = true) → (((0 : Int) ≤ x2_hi) ∧ (x2_hi ≤ (18446744073709551615 : Int))))) →
    (h38 : (t5_0 = true) → (x3_lo = x2_lo)) →
    (h39 : (t5_0 = false) → (x3_lo = x1_lo)) →
    (h40 : (t5_0 = true) → (x3_hi = x1_hi)) →
    (h41 : (t5_0 = false) → (x3_hi = x2_hi)) →
    (h42 : (x3_lo ≤ x3_hi) ∧ (x3_hi ≤ (Makoto.Seq.len x0_data))) →
    (h43 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x3_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h44 : (x3_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) →
    ((0 : Int) ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))

def G16 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int) (x0_mid : Int) (t4_0 : Int) (x0_v : Int) (t5_0 : Bool) (t6_0 : Int) (x2_lo : Int) (t7_0 : Bool) (x2_hi : Int) (x3_lo : Int) (x3_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h19 : t3_0 = (t2_0 / (2 : Int))) →
    (h20 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h21 : x0_mid = (x1_lo + t3_0)) →
    (h22 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h23 : t4_0 = x0_mid) →
    (h24 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h25 : t4_0 < (Makoto.Seq.len x0_data)) →
    (h26 : x0_v = (Makoto.Seq.get x0_data t4_0)) →
    (h27 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h28 : t5_0 = (decide (x0_v < x0_target))) →
    (h29 : (t5_0 = true) ∨ (t5_0 = false)) →
    (h30 : (t5_0 = true) → (t6_0 = (x0_mid + (1 : Int)))) →
    (h31 : (t5_0 = true) → (((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int)))) →
    (h32 : (t5_0 = true) → (x2_lo = t6_0)) →
    (h33 : (t5_0 = true) → (((0 : Int) ≤ x2_lo) ∧ (x2_lo ≤ (18446744073709551615 : Int)))) →
    (h34 : (t5_0 = false) → (t7_0 = (decide (x0_v > x0_target)))) →
    (h35 : (t5_0 = false) → (t7_0 = true)) →
    (h36 : (t5_0 = false) → ((t7_0 = true) → (x2_hi = x0_mid))) →
    (h37 : (t5_0 = false) → ((t7_0 = true) → (((0 : Int) ≤ x2_hi) ∧ (x2_hi ≤ (18446744073709551615 : Int))))) →
    (h38 : (t5_0 = true) → (x3_lo = x2_lo)) →
    (h39 : (t5_0 = false) → (x3_lo = x1_lo)) →
    (h40 : (t5_0 = true) → (x3_hi = x1_hi)) →
    (h41 : (t5_0 = false) → (x3_hi = x2_hi)) →
    (h42 : (x3_lo ≤ x3_hi) ∧ (x3_hi ≤ (Makoto.Seq.len x0_data))) →
    (h43 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x3_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    ∀ b6_i : Int, ((x3_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)

def G17 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int) (x0_mid : Int) (t4_0 : Int) (x0_v : Int) (t5_0 : Bool) (t6_0 : Int) (x2_lo : Int) (t7_0 : Bool) (x2_hi : Int) (x3_lo : Int) (x3_hi : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h19 : t3_0 = (t2_0 / (2 : Int))) →
    (h20 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h21 : x0_mid = (x1_lo + t3_0)) →
    (h22 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h23 : t4_0 = x0_mid) →
    (h24 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h25 : t4_0 < (Makoto.Seq.len x0_data)) →
    (h26 : x0_v = (Makoto.Seq.get x0_data t4_0)) →
    (h27 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h28 : t5_0 = (decide (x0_v < x0_target))) →
    (h29 : (t5_0 = true) ∨ (t5_0 = false)) →
    (h30 : (t5_0 = true) → (t6_0 = (x0_mid + (1 : Int)))) →
    (h31 : (t5_0 = true) → (((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (18446744073709551615 : Int)))) →
    (h32 : (t5_0 = true) → (x2_lo = t6_0)) →
    (h33 : (t5_0 = true) → (((0 : Int) ≤ x2_lo) ∧ (x2_lo ≤ (18446744073709551615 : Int)))) →
    (h34 : (t5_0 = false) → (t7_0 = (decide (x0_v > x0_target)))) →
    (h35 : (t5_0 = false) → (t7_0 = true)) →
    (h36 : (t5_0 = false) → ((t7_0 = true) → (x2_hi = x0_mid))) →
    (h37 : (t5_0 = false) → ((t7_0 = true) → (((0 : Int) ≤ x2_hi) ∧ (x2_hi ≤ (18446744073709551615 : Int))))) →
    (h38 : (t5_0 = true) → (x3_lo = x2_lo)) →
    (h39 : (t5_0 = false) → (x3_lo = x1_lo)) →
    (h40 : (t5_0 = true) → (x3_hi = x1_hi)) →
    (h41 : (t5_0 = false) → (x3_hi = x2_hi)) →
    (h42 : (x3_lo ≤ x3_hi) ∧ (x3_hi ≤ (Makoto.Seq.len x0_data))) →
    (h43 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x3_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h44 : ∀ b6_i : Int, ((x3_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    ((0 : Int) ≤ (x1_hi - x1_lo)) ∧ ((x3_hi - x3_lo) < (x1_hi - x1_lo))

def G18 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    ((0 : Int) ≤ (x1_hi - x1_lo)) ∧ ((x1_hi - x1_lo) ≤ (18446744073709551615 : Int))

def G19 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (2 : Int) ≠ (0 : Int)

def G20 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h19 : t3_0 = (t2_0 / (2 : Int))) →
    (h20 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    ((0 : Int) ≤ (x1_lo + t3_0)) ∧ ((x1_lo + t3_0) ≤ (18446744073709551615 : Int))

def G21 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int) (x0_mid : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h19 : t3_0 = (t2_0 / (2 : Int))) →
    (h20 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h21 : x0_mid = (x1_lo + t3_0)) →
    (h22 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    x0_mid < (Makoto.Seq.len x0_data)

def G22 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int) (x0_mid : Int) (t4_0 : Int) (x0_v : Int) (t5_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h19 : t3_0 = (t2_0 / (2 : Int))) →
    (h20 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h21 : x0_mid = (x1_lo + t3_0)) →
    (h22 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h23 : t4_0 = x0_mid) →
    (h24 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h25 : t4_0 < (Makoto.Seq.len x0_data)) →
    (h26 : x0_v = (Makoto.Seq.get x0_data t4_0)) →
    (h27 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h28 : t5_0 = (decide (x0_v < x0_target))) →
    (h29 : t5_0 = true) →
    ((0 : Int) ≤ (x0_mid + (1 : Int))) ∧ ((x0_mid + (1 : Int)) ≤ (18446744073709551615 : Int))

def G23 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t2_0 : Int) (t3_0 : Int) (x0_mid : Int) (t4_0 : Int) (x0_v : Int) (t5_0 : Bool) (t7_0 : Bool) (t8_0 : Option Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = true) →
    (h17 : t2_0 = (x1_hi - x1_lo)) →
    (h18 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h19 : t3_0 = (t2_0 / (2 : Int))) →
    (h20 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h21 : x0_mid = (x1_lo + t3_0)) →
    (h22 : ((0 : Int) ≤ x0_mid) ∧ (x0_mid ≤ (18446744073709551615 : Int))) →
    (h23 : t4_0 = x0_mid) →
    (h24 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h25 : t4_0 < (Makoto.Seq.len x0_data)) →
    (h26 : x0_v = (Makoto.Seq.get x0_data t4_0)) →
    (h27 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (4294967295 : Int))) →
    (h28 : t5_0 = (decide (x0_v < x0_target))) →
    (h29 : t5_0 = false) →
    (h30 : t7_0 = (decide (x0_v > x0_target))) →
    (h31 : t7_0 = false) →
    (h32 : t8_0 = (some x0_mid)) →
    (h33 : ∀ w0 : Int, (t8_0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    match t8_0 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_data)) ∧ ((Makoto.Seq.get x0_data b0_k) = x0_target)) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b1_i) ≠ x0_target))

def G24 : Prop :=
  ∀ (x0_data : List Int) (x0_target : Int) (x0_lo : Int) (t0_0 : Int) (x0_hi : Int) (x1_lo : Int) (x1_hi : Int) (t1_0 : Bool) (t9_0 : Option Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_data)) ∧ (((Makoto.Seq.len x0_data) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (4294967295 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_target) ∧ (x0_target ≤ (4294967295 : Int))) →
    (h3 : MakotoPkg.m_main.sf_sorted x0_data) →
    (h4 : x0_lo = (0 : Int)) →
    (h5 : ((0 : Int) ≤ x0_lo) ∧ (x0_lo ≤ (18446744073709551615 : Int))) →
    (h6 : t0_0 = (Makoto.Seq.len x0_data)) →
    (h7 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x0_hi = t0_0) →
    (h9 : ((0 : Int) ≤ x0_hi) ∧ (x0_hi ≤ (18446744073709551615 : Int))) →
    (h10 : ((0 : Int) ≤ x1_lo) ∧ (x1_lo ≤ (18446744073709551615 : Int))) →
    (h11 : ((0 : Int) ≤ x1_hi) ∧ (x1_hi ≤ (18446744073709551615 : Int))) →
    (h12 : (x1_lo ≤ x1_hi) ∧ (x1_hi ≤ (Makoto.Seq.len x0_data))) →
    (h13 : ∀ b5_i : Int, (((0 : Int) ≤ b5_i) ∧ (b5_i < x1_lo)) → ((Makoto.Seq.get x0_data b5_i) < x0_target)) →
    (h14 : ∀ b6_i : Int, ((x1_hi ≤ b6_i) ∧ (b6_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b6_i) > x0_target)) →
    (h15 : t1_0 = (decide (x1_lo < x1_hi))) →
    (h16 : t1_0 = false) →
    (h17 : t9_0 = (none : Option Int)) →
    (h18 : ∀ w0 : Int, (t9_0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    match t9_0 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_data)) ∧ ((Makoto.Seq.get x0_data b0_k) = x0_target)) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_data))) → ((Makoto.Seq.get x0_data b1_i) ≠ x0_target))

def G25 : Prop :=
  ∀ (x0_r : Option Int) (x0_k : Int),
    (h1 : ∀ w0 : Int, (x0_r = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h2 : (Option.isSome x0_r) = true) →
    (h3 : x0_r = (some x0_k)) →
    (h4 : ((0 : Int) ≤ x0_k) ∧ (x0_k ≤ (18446744073709551615 : Int))) →
    ((0 : Int) ≤ x0_k) ∧ (x0_k ≤ (18446744073709551615 : Int))

def G26 : Prop :=
  ∀ (x0_a : List Int) (x0_e : List Int),
    (h1 : x0_a = ([(1 : Int), (3 : Int), (5 : Int), (7 : Int), (9 : Int), (11 : Int)] : List Int)) →
    (h2 : ((Makoto.Seq.len x0_a) = (6 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (6 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int)))))) →
    (h3 : x0_e = ([] : List Int)) →
    (h4 : ((Makoto.Seq.len x0_e) = (0 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (0 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_e w0)) ∧ ((Makoto.Seq.get x0_e w0) ≤ (4294967295 : Int)))))) →
    MakotoPkg.m_main.sf_sorted x0_a

def G27 : Prop :=
  ∀ (x0_a : List Int) (x0_e : List Int) (cr2 : Option Int) (t0_0 : Option Int),
    (h1 : x0_a = ([(1 : Int), (3 : Int), (5 : Int), (7 : Int), (9 : Int), (11 : Int)] : List Int)) →
    (h2 : ((Makoto.Seq.len x0_a) = (6 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (6 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int)))))) →
    (h3 : x0_e = ([] : List Int)) →
    (h4 : ((Makoto.Seq.len x0_e) = (0 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (0 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_e w0)) ∧ ((Makoto.Seq.get x0_e w0) ≤ (4294967295 : Int)))))) →
    (h5 : ∀ w0 : Int, (cr2 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h6 : match cr2 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (7 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (7 : Int)))) →
    (h7 : t0_0 = cr2) →
    MakotoPkg.m_main.sf_sorted x0_a

def G28 : Prop :=
  ∀ (x0_a : List Int) (x0_e : List Int) (cr2 : Option Int) (t0_0 : Option Int) (cr4 : Option Int) (t1_0 : Option Int),
    (h1 : x0_a = ([(1 : Int), (3 : Int), (5 : Int), (7 : Int), (9 : Int), (11 : Int)] : List Int)) →
    (h2 : ((Makoto.Seq.len x0_a) = (6 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (6 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int)))))) →
    (h3 : x0_e = ([] : List Int)) →
    (h4 : ((Makoto.Seq.len x0_e) = (0 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (0 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_e w0)) ∧ ((Makoto.Seq.get x0_e w0) ≤ (4294967295 : Int)))))) →
    (h5 : ∀ w0 : Int, (cr2 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h6 : match cr2 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (7 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (7 : Int)))) →
    (h7 : t0_0 = cr2) →
    (h8 : ∀ w0 : Int, (cr4 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h9 : match cr4 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (4 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (4 : Int)))) →
    (h10 : t1_0 = cr4) →
    MakotoPkg.m_main.sf_sorted x0_a

def G29 : Prop :=
  ∀ (x0_a : List Int) (x0_e : List Int) (cr2 : Option Int) (t0_0 : Option Int) (cr4 : Option Int) (t1_0 : Option Int) (cr6 : Option Int) (t2_0 : Option Int),
    (h1 : x0_a = ([(1 : Int), (3 : Int), (5 : Int), (7 : Int), (9 : Int), (11 : Int)] : List Int)) →
    (h2 : ((Makoto.Seq.len x0_a) = (6 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (6 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int)))))) →
    (h3 : x0_e = ([] : List Int)) →
    (h4 : ((Makoto.Seq.len x0_e) = (0 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (0 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_e w0)) ∧ ((Makoto.Seq.get x0_e w0) ≤ (4294967295 : Int)))))) →
    (h5 : ∀ w0 : Int, (cr2 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h6 : match cr2 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (7 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (7 : Int)))) →
    (h7 : t0_0 = cr2) →
    (h8 : ∀ w0 : Int, (cr4 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h9 : match cr4 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (4 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (4 : Int)))) →
    (h10 : t1_0 = cr4) →
    (h11 : ∀ w0 : Int, (cr6 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h12 : match cr6 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (1 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (1 : Int)))) →
    (h13 : t2_0 = cr6) →
    MakotoPkg.m_main.sf_sorted x0_a

def G30 : Prop :=
  ∀ (x0_a : List Int) (x0_e : List Int) (cr2 : Option Int) (t0_0 : Option Int) (cr4 : Option Int) (t1_0 : Option Int) (cr6 : Option Int) (t2_0 : Option Int) (cr8 : Option Int) (t3_0 : Option Int),
    (h1 : x0_a = ([(1 : Int), (3 : Int), (5 : Int), (7 : Int), (9 : Int), (11 : Int)] : List Int)) →
    (h2 : ((Makoto.Seq.len x0_a) = (6 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (6 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int)))))) →
    (h3 : x0_e = ([] : List Int)) →
    (h4 : ((Makoto.Seq.len x0_e) = (0 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (0 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_e w0)) ∧ ((Makoto.Seq.get x0_e w0) ≤ (4294967295 : Int)))))) →
    (h5 : ∀ w0 : Int, (cr2 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h6 : match cr2 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (7 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (7 : Int)))) →
    (h7 : t0_0 = cr2) →
    (h8 : ∀ w0 : Int, (cr4 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h9 : match cr4 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (4 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (4 : Int)))) →
    (h10 : t1_0 = cr4) →
    (h11 : ∀ w0 : Int, (cr6 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h12 : match cr6 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (1 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (1 : Int)))) →
    (h13 : t2_0 = cr6) →
    (h14 : ∀ w0 : Int, (cr8 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h15 : match cr8 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (11 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (11 : Int)))) →
    (h16 : t3_0 = cr8) →
    MakotoPkg.m_main.sf_sorted x0_e

def G31 : Prop :=
  ∀ (x0_a : List Int),
    (h1 : x0_a = ([(2 : Int), (4 : Int), (6 : Int), (8 : Int)] : List Int)) →
    (h2 : ((Makoto.Seq.len x0_a) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int)))))) →
    MakotoPkg.m_main.sf_sorted x0_a

def G32 : Prop :=
  ∀ (x0_a : List Int) (cr1 : Option Int) (t0_0 : Option Int) (x0_r : Option Int),
    (h1 : x0_a = ([(2 : Int), (4 : Int), (6 : Int), (8 : Int)] : List Int)) →
    (h2 : ((Makoto.Seq.len x0_a) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (4294967295 : Int)))))) →
    (h3 : ∀ w0 : Int, (cr1 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    (h4 : match cr1 with | some b0_k => ((b0_k < (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.get x0_a b0_k) = (6 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len x0_a))) → ((Makoto.Seq.get x0_a b1_i) ≠ (6 : Int)))) →
    (h5 : t0_0 = cr1) →
    (h6 : x0_r = t0_0) →
    (h7 : ∀ w0 : Int, (x0_r = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))) →
    x0_r = (some (2 : Int))

def G33 : Prop :=
  (((0 : Int) ≤ (Makoto.Seq.len ([(1 : Int), (3 : Int), (5 : Int)] : List Int))) ∧ (((Makoto.Seq.len ([(1 : Int), (3 : Int), (5 : Int)] : List Int)) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len ([(1 : Int), (3 : Int), (5 : Int)] : List Int))) → (((0 : Int) ≤ (Makoto.Seq.get ([(1 : Int), (3 : Int), (5 : Int)] : List Int) w0)) ∧ ((Makoto.Seq.get ([(1 : Int), (3 : Int), (5 : Int)] : List Int) w0) ≤ (4294967295 : Int))))))) ∧ ((((0 : Int) ≤ (3 : Int)) ∧ ((3 : Int) ≤ (4294967295 : Int))) ∧ (∀ w0 : Int, ((some (1 : Int)) = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))))

def G34 : Prop :=
  MakotoPkg.m_main.sf_sorted ([(1 : Int), (3 : Int), (5 : Int)] : List Int)

def G35 : Prop :=
  match (some (1 : Int)) with | some b0_k => ((b0_k < (Makoto.Seq.len ([(1 : Int), (3 : Int), (5 : Int)] : List Int))) ∧ ((Makoto.Seq.get ([(1 : Int), (3 : Int), (5 : Int)] : List Int) b0_k) = (3 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len ([(1 : Int), (3 : Int), (5 : Int)] : List Int)))) → ((Makoto.Seq.get ([(1 : Int), (3 : Int), (5 : Int)] : List Int) b1_i) ≠ (3 : Int)))

def G36 : Prop :=
  (((0 : Int) ≤ (Makoto.Seq.len ([(1 : Int), (3 : Int), (5 : Int)] : List Int))) ∧ (((Makoto.Seq.len ([(1 : Int), (3 : Int), (5 : Int)] : List Int)) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len ([(1 : Int), (3 : Int), (5 : Int)] : List Int))) → (((0 : Int) ≤ (Makoto.Seq.get ([(1 : Int), (3 : Int), (5 : Int)] : List Int) w0)) ∧ ((Makoto.Seq.get ([(1 : Int), (3 : Int), (5 : Int)] : List Int) w0) ≤ (4294967295 : Int))))))) ∧ ((((0 : Int) ≤ (4 : Int)) ∧ ((4 : Int) ≤ (4294967295 : Int))) ∧ (∀ w0 : Int, ((some (0 : Int)) = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))))

def G37 : Prop :=
  MakotoPkg.m_main.sf_sorted ([(1 : Int), (3 : Int), (5 : Int)] : List Int)

def G38 : Prop :=
  ¬(match (some (0 : Int)) with | some b0_k => ((b0_k < (Makoto.Seq.len ([(1 : Int), (3 : Int), (5 : Int)] : List Int))) ∧ ((Makoto.Seq.get ([(1 : Int), (3 : Int), (5 : Int)] : List Int) b0_k) = (4 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len ([(1 : Int), (3 : Int), (5 : Int)] : List Int)))) → ((Makoto.Seq.get ([(1 : Int), (3 : Int), (5 : Int)] : List Int) b1_i) ≠ (4 : Int))))

def G39 : Prop :=
  (((0 : Int) ≤ (Makoto.Seq.len ([] : List Int))) ∧ (((Makoto.Seq.len ([] : List Int)) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len ([] : List Int))) → (((0 : Int) ≤ (Makoto.Seq.get ([] : List Int) w0)) ∧ ((Makoto.Seq.get ([] : List Int) w0) ≤ (4294967295 : Int))))))) ∧ ((((0 : Int) ≤ (4 : Int)) ∧ ((4 : Int) ≤ (4294967295 : Int))) ∧ (∀ w0 : Int, ((none : Option Int) = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (18446744073709551615 : Int)))))

def G40 : Prop :=
  MakotoPkg.m_main.sf_sorted ([] : List Int)

def G41 : Prop :=
  match (none : Option Int) with | some b0_k => ((b0_k < (Makoto.Seq.len ([] : List Int))) ∧ ((Makoto.Seq.get ([] : List Int) b0_k) = (4 : Int))) | none => (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (Makoto.Seq.len ([] : List Int)))) → ((Makoto.Seq.get ([] : List Int) b1_i) ≠ (4 : Int)))

end MakotoPkg.Goals
