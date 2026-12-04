import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (t0_0 : Int),
    (h1 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h2 : t0_0 = x0_p.f_x) →
    (h3 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    ((-2147483648 : Int) ≤ (t0_0 + (1 : Int))) ∧ ((t0_0 + (1 : Int)) ≤ (2147483647 : Int))

def G2 : Prop :=
  ∀ (x0_buf : List Int) (x0_v : Int) (x0_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_buf)) ∧ (((Makoto.Seq.len x0_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x0_buf w0)) ∧ ((Makoto.Seq.get x0_buf w0) ≤ (255 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (255 : Int))) →
    (h3 : x0_i = (0 : Int)) →
    (h4 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    x0_i ≤ (Makoto.Seq.len x0_buf)

def G3 : Prop :=
  ∀ (x0_buf : List Int) (x0_v : Int) (x0_i : Int) (x1_buf : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (x2_buf : List Int) (t3_0 : Int) (x2_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_buf)) ∧ (((Makoto.Seq.len x0_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x0_buf w0)) ∧ ((Makoto.Seq.get x0_buf w0) ≤ (255 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (255 : Int))) →
    (h3 : x0_i = (0 : Int)) →
    (h4 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h5 : ((0 : Int) ≤ (Makoto.Seq.len x1_buf)) ∧ (((Makoto.Seq.len x1_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x1_buf w0)) ∧ ((Makoto.Seq.get x1_buf w0) ≤ (255 : Int))))))) →
    (h6 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h7 : (Makoto.Seq.len x1_buf) = (Makoto.Seq.len x0_buf)) →
    (h8 : x1_i ≤ (Makoto.Seq.len x1_buf)) →
    (h9 : t0_0 = (Makoto.Seq.len x1_buf)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    (h13 : t2_0 = x1_i) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x1_buf)) →
    (h16 : x2_buf = (Makoto.Seq.update x1_buf t2_0 x0_v)) →
    (h17 : ((0 : Int) ≤ (Makoto.Seq.len x2_buf)) ∧ (((Makoto.Seq.len x2_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x2_buf w0)) ∧ ((Makoto.Seq.get x2_buf w0) ≤ (255 : Int))))))) →
    (h18 : t3_0 = (x1_i + (1 : Int))) →
    (h19 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h20 : x2_i = t3_0) →
    (h21 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →
    x2_i ≤ (Makoto.Seq.len x2_buf)

def G4 : Prop :=
  ∀ (x0_buf : List Int) (x0_v : Int) (x0_i : Int) (x1_buf : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (x2_buf : List Int) (t3_0 : Int) (x2_i : Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_buf)) ∧ (((Makoto.Seq.len x0_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x0_buf w0)) ∧ ((Makoto.Seq.get x0_buf w0) ≤ (255 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (255 : Int))) →
    (h3 : x0_i = (0 : Int)) →
    (h4 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h5 : ((0 : Int) ≤ (Makoto.Seq.len x1_buf)) ∧ (((Makoto.Seq.len x1_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x1_buf w0)) ∧ ((Makoto.Seq.get x1_buf w0) ≤ (255 : Int))))))) →
    (h6 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h7 : (Makoto.Seq.len x1_buf) = (Makoto.Seq.len x0_buf)) →
    (h8 : x1_i ≤ (Makoto.Seq.len x1_buf)) →
    (h9 : t0_0 = (Makoto.Seq.len x1_buf)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    (h13 : t2_0 = x1_i) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x1_buf)) →
    (h16 : x2_buf = (Makoto.Seq.update x1_buf t2_0 x0_v)) →
    (h17 : ((0 : Int) ≤ (Makoto.Seq.len x2_buf)) ∧ (((Makoto.Seq.len x2_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x2_buf w0)) ∧ ((Makoto.Seq.get x2_buf w0) ≤ (255 : Int))))))) →
    (h18 : t3_0 = (x1_i + (1 : Int))) →
    (h19 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h20 : x2_i = t3_0) →
    (h21 : ((0 : Int) ≤ x2_i) ∧ (x2_i ≤ (18446744073709551615 : Int))) →
    (h22 : x2_i ≤ (Makoto.Seq.len x2_buf)) →
    ((0 : Int) ≤ ((Makoto.Seq.len x1_buf) - x1_i)) ∧ (((Makoto.Seq.len x2_buf) - x2_i) < ((Makoto.Seq.len x1_buf) - x1_i))

def G5 : Prop :=
  ∀ (x0_buf : List Int) (x0_v : Int) (x0_i : Int) (x1_buf : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_buf)) ∧ (((Makoto.Seq.len x0_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x0_buf w0)) ∧ ((Makoto.Seq.get x0_buf w0) ≤ (255 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (255 : Int))) →
    (h3 : x0_i = (0 : Int)) →
    (h4 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h5 : ((0 : Int) ≤ (Makoto.Seq.len x1_buf)) ∧ (((Makoto.Seq.len x1_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x1_buf w0)) ∧ ((Makoto.Seq.get x1_buf w0) ≤ (255 : Int))))))) →
    (h6 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h7 : (Makoto.Seq.len x1_buf) = (Makoto.Seq.len x0_buf)) →
    (h8 : x1_i ≤ (Makoto.Seq.len x1_buf)) →
    (h9 : t0_0 = (Makoto.Seq.len x1_buf)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    x1_i < (Makoto.Seq.len x1_buf)

def G6 : Prop :=
  ∀ (x0_buf : List Int) (x0_v : Int) (x0_i : Int) (x1_buf : List Int) (x1_i : Int) (t0_0 : Int) (t1_0 : Bool) (t2_0 : Int) (x2_buf : List Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_buf)) ∧ (((Makoto.Seq.len x0_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x0_buf w0)) ∧ ((Makoto.Seq.get x0_buf w0) ≤ (255 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_v) ∧ (x0_v ≤ (255 : Int))) →
    (h3 : x0_i = (0 : Int)) →
    (h4 : ((0 : Int) ≤ x0_i) ∧ (x0_i ≤ (18446744073709551615 : Int))) →
    (h5 : ((0 : Int) ≤ (Makoto.Seq.len x1_buf)) ∧ (((Makoto.Seq.len x1_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x1_buf w0)) ∧ ((Makoto.Seq.get x1_buf w0) ≤ (255 : Int))))))) →
    (h6 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
    (h7 : (Makoto.Seq.len x1_buf) = (Makoto.Seq.len x0_buf)) →
    (h8 : x1_i ≤ (Makoto.Seq.len x1_buf)) →
    (h9 : t0_0 = (Makoto.Seq.len x1_buf)) →
    (h10 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h11 : t1_0 = (decide (x1_i < t0_0))) →
    (h12 : t1_0 = true) →
    (h13 : t2_0 = x1_i) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x1_buf)) →
    (h16 : x2_buf = (Makoto.Seq.update x1_buf t2_0 x0_v)) →
    (h17 : ((0 : Int) ≤ (Makoto.Seq.len x2_buf)) ∧ (((Makoto.Seq.len x2_buf) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x2_buf w0)) ∧ ((Makoto.Seq.get x2_buf w0) ≤ (255 : Int))))))) →
    ((0 : Int) ≤ (x1_i + (1 : Int))) ∧ ((x1_i + (1 : Int)) ≤ (18446744073709551615 : Int))

def G7 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    ((-2147483648 : Int) ≤ (t0_0 + (9 : Int))) ∧ ((t0_0 + (9 : Int)) ≤ (2147483647 : Int))

def G8 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    ((-9223372036854775808 : Int) ≤ t2_0) ∧ (t2_0 ≤ (9223372036854775807 : Int))

def G9 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int) (t4_0 : Int) (t3_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    (h19 : t4_0 = t2_0) →
    (h20 : ((-9223372036854775808 : Int) ≤ t4_0) ∧ (t4_0 ≤ (9223372036854775807 : Int))) →
    (h21 : t3_0 = x2_q.f_x) →
    (h22 : ((-2147483648 : Int) ≤ t3_0) ∧ (t3_0 ≤ (2147483647 : Int))) →
    ((-9223372036854775808 : Int) ≤ t3_0) ∧ (t3_0 ≤ (9223372036854775807 : Int))

def G10 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int) (t4_0 : Int) (t3_0 : Int) (t5_0 : Int) (t6_0 : List Int) (x0_b : MakotoPkg.m_main.T_Buf) (x0_b2 : MakotoPkg.m_main.T_Buf) (t7_0 : Int) (cw20_0 : List Int) (x1_b2 : MakotoPkg.m_main.T_Buf),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    (h19 : t4_0 = t2_0) →
    (h20 : ((-9223372036854775808 : Int) ≤ t4_0) ∧ (t4_0 ≤ (9223372036854775807 : Int))) →
    (h21 : t3_0 = x2_q.f_x) →
    (h22 : ((-2147483648 : Int) ≤ t3_0) ∧ (t3_0 ≤ (2147483647 : Int))) →
    (h23 : t5_0 = t3_0) →
    (h24 : ((-9223372036854775808 : Int) ≤ t5_0) ∧ (t5_0 ≤ (9223372036854775807 : Int))) →
    (h25 : t6_0 = (List.replicate (4 : Nat) (0 : Int))) →
    (h26 : ((Makoto.Seq.len t6_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t6_0 w0)) ∧ ((Makoto.Seq.get t6_0 w0) ≤ (255 : Int)))))) →
    (h27 : x0_b = ({ f_data := t6_0, f_fill := (7 : Int) } : MakotoPkg.m_main.T_Buf)) →
    (h28 : (((Makoto.Seq.len x0_b.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b.f_data w0)) ∧ ((Makoto.Seq.get x0_b.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b.f_fill) ∧ (x0_b.f_fill ≤ (255 : Int)))) →
    (h29 : x0_b2 = x0_b) →
    (h30 : (((Makoto.Seq.len x0_b2.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b2.f_data w0)) ∧ ((Makoto.Seq.get x0_b2.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b2.f_fill) ∧ (x0_b2.f_fill ≤ (255 : Int)))) →
    (h31 : t7_0 = x0_b2.f_fill) →
    (h32 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (255 : Int))) →
    (h33 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →
    (h34 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x0_b2.f_data)) →
    (h35 : x1_b2 = ({ x0_b2 with f_data := cw20_0 })) →
    (0 : Int) < (Makoto.Seq.len x1_b2.f_data)

def G11 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int) (t4_0 : Int) (t3_0 : Int) (t5_0 : Int) (t6_0 : List Int) (x0_b : MakotoPkg.m_main.T_Buf) (x0_b2 : MakotoPkg.m_main.T_Buf) (t7_0 : Int) (cw20_0 : List Int) (x1_b2 : MakotoPkg.m_main.T_Buf) (t8_0 : Int) (t9_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    (h19 : t4_0 = t2_0) →
    (h20 : ((-9223372036854775808 : Int) ≤ t4_0) ∧ (t4_0 ≤ (9223372036854775807 : Int))) →
    (h21 : t3_0 = x2_q.f_x) →
    (h22 : ((-2147483648 : Int) ≤ t3_0) ∧ (t3_0 ≤ (2147483647 : Int))) →
    (h23 : t5_0 = t3_0) →
    (h24 : ((-9223372036854775808 : Int) ≤ t5_0) ∧ (t5_0 ≤ (9223372036854775807 : Int))) →
    (h25 : t6_0 = (List.replicate (4 : Nat) (0 : Int))) →
    (h26 : ((Makoto.Seq.len t6_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t6_0 w0)) ∧ ((Makoto.Seq.get t6_0 w0) ≤ (255 : Int)))))) →
    (h27 : x0_b = ({ f_data := t6_0, f_fill := (7 : Int) } : MakotoPkg.m_main.T_Buf)) →
    (h28 : (((Makoto.Seq.len x0_b.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b.f_data w0)) ∧ ((Makoto.Seq.get x0_b.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b.f_fill) ∧ (x0_b.f_fill ≤ (255 : Int)))) →
    (h29 : x0_b2 = x0_b) →
    (h30 : (((Makoto.Seq.len x0_b2.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b2.f_data w0)) ∧ ((Makoto.Seq.get x0_b2.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b2.f_fill) ∧ (x0_b2.f_fill ≤ (255 : Int)))) →
    (h31 : t7_0 = x0_b2.f_fill) →
    (h32 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (255 : Int))) →
    (h33 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →
    (h34 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x0_b2.f_data)) →
    (h35 : x1_b2 = ({ x0_b2 with f_data := cw20_0 })) →
    (h36 : t8_0 = (0 : Int)) →
    (h37 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h38 : t8_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h39 : t9_0 = (Makoto.Seq.get x1_b2.f_data t8_0)) →
    (h40 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (255 : Int))) →
    ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (18446744073709551615 : Int))

def G12 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int) (t4_0 : Int) (t3_0 : Int) (t5_0 : Int) (t6_0 : List Int) (x0_b : MakotoPkg.m_main.T_Buf) (x0_b2 : MakotoPkg.m_main.T_Buf) (t7_0 : Int) (cw20_0 : List Int) (x1_b2 : MakotoPkg.m_main.T_Buf) (t8_0 : Int) (t9_0 : Int) (t12_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    (h19 : t4_0 = t2_0) →
    (h20 : ((-9223372036854775808 : Int) ≤ t4_0) ∧ (t4_0 ≤ (9223372036854775807 : Int))) →
    (h21 : t3_0 = x2_q.f_x) →
    (h22 : ((-2147483648 : Int) ≤ t3_0) ∧ (t3_0 ≤ (2147483647 : Int))) →
    (h23 : t5_0 = t3_0) →
    (h24 : ((-9223372036854775808 : Int) ≤ t5_0) ∧ (t5_0 ≤ (9223372036854775807 : Int))) →
    (h25 : t6_0 = (List.replicate (4 : Nat) (0 : Int))) →
    (h26 : ((Makoto.Seq.len t6_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t6_0 w0)) ∧ ((Makoto.Seq.get t6_0 w0) ≤ (255 : Int)))))) →
    (h27 : x0_b = ({ f_data := t6_0, f_fill := (7 : Int) } : MakotoPkg.m_main.T_Buf)) →
    (h28 : (((Makoto.Seq.len x0_b.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b.f_data w0)) ∧ ((Makoto.Seq.get x0_b.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b.f_fill) ∧ (x0_b.f_fill ≤ (255 : Int)))) →
    (h29 : x0_b2 = x0_b) →
    (h30 : (((Makoto.Seq.len x0_b2.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b2.f_data w0)) ∧ ((Makoto.Seq.get x0_b2.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b2.f_fill) ∧ (x0_b2.f_fill ≤ (255 : Int)))) →
    (h31 : t7_0 = x0_b2.f_fill) →
    (h32 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (255 : Int))) →
    (h33 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →
    (h34 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x0_b2.f_data)) →
    (h35 : x1_b2 = ({ x0_b2 with f_data := cw20_0 })) →
    (h36 : t8_0 = (0 : Int)) →
    (h37 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h38 : t8_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h39 : t9_0 = (Makoto.Seq.get x1_b2.f_data t8_0)) →
    (h40 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (255 : Int))) →
    (h41 : t12_0 = t9_0) →
    (h42 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →
    (3 : Int) < (Makoto.Seq.len x1_b2.f_data)

def G13 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int) (t4_0 : Int) (t3_0 : Int) (t5_0 : Int) (t6_0 : List Int) (x0_b : MakotoPkg.m_main.T_Buf) (x0_b2 : MakotoPkg.m_main.T_Buf) (t7_0 : Int) (cw20_0 : List Int) (x1_b2 : MakotoPkg.m_main.T_Buf) (t8_0 : Int) (t9_0 : Int) (t12_0 : Int) (t10_0 : Int) (t11_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    (h19 : t4_0 = t2_0) →
    (h20 : ((-9223372036854775808 : Int) ≤ t4_0) ∧ (t4_0 ≤ (9223372036854775807 : Int))) →
    (h21 : t3_0 = x2_q.f_x) →
    (h22 : ((-2147483648 : Int) ≤ t3_0) ∧ (t3_0 ≤ (2147483647 : Int))) →
    (h23 : t5_0 = t3_0) →
    (h24 : ((-9223372036854775808 : Int) ≤ t5_0) ∧ (t5_0 ≤ (9223372036854775807 : Int))) →
    (h25 : t6_0 = (List.replicate (4 : Nat) (0 : Int))) →
    (h26 : ((Makoto.Seq.len t6_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t6_0 w0)) ∧ ((Makoto.Seq.get t6_0 w0) ≤ (255 : Int)))))) →
    (h27 : x0_b = ({ f_data := t6_0, f_fill := (7 : Int) } : MakotoPkg.m_main.T_Buf)) →
    (h28 : (((Makoto.Seq.len x0_b.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b.f_data w0)) ∧ ((Makoto.Seq.get x0_b.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b.f_fill) ∧ (x0_b.f_fill ≤ (255 : Int)))) →
    (h29 : x0_b2 = x0_b) →
    (h30 : (((Makoto.Seq.len x0_b2.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b2.f_data w0)) ∧ ((Makoto.Seq.get x0_b2.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b2.f_fill) ∧ (x0_b2.f_fill ≤ (255 : Int)))) →
    (h31 : t7_0 = x0_b2.f_fill) →
    (h32 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (255 : Int))) →
    (h33 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →
    (h34 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x0_b2.f_data)) →
    (h35 : x1_b2 = ({ x0_b2 with f_data := cw20_0 })) →
    (h36 : t8_0 = (0 : Int)) →
    (h37 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h38 : t8_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h39 : t9_0 = (Makoto.Seq.get x1_b2.f_data t8_0)) →
    (h40 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (255 : Int))) →
    (h41 : t12_0 = t9_0) →
    (h42 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →
    (h43 : t10_0 = (3 : Int)) →
    (h44 : ((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int))) →
    (h45 : t10_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h46 : t11_0 = (Makoto.Seq.get x1_b2.f_data t10_0)) →
    (h47 : ((0 : Int) ≤ t11_0) ∧ (t11_0 ≤ (255 : Int))) →
    ((0 : Int) ≤ t11_0) ∧ (t11_0 ≤ (18446744073709551615 : Int))

def G14 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int) (t4_0 : Int) (t3_0 : Int) (t5_0 : Int) (t6_0 : List Int) (x0_b : MakotoPkg.m_main.T_Buf) (x0_b2 : MakotoPkg.m_main.T_Buf) (t7_0 : Int) (cw20_0 : List Int) (x1_b2 : MakotoPkg.m_main.T_Buf) (t8_0 : Int) (t9_0 : Int) (t12_0 : Int) (t10_0 : Int) (t11_0 : Int) (t13_0 : Int) (x0_z : List Int) (t14_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    (h19 : t4_0 = t2_0) →
    (h20 : ((-9223372036854775808 : Int) ≤ t4_0) ∧ (t4_0 ≤ (9223372036854775807 : Int))) →
    (h21 : t3_0 = x2_q.f_x) →
    (h22 : ((-2147483648 : Int) ≤ t3_0) ∧ (t3_0 ≤ (2147483647 : Int))) →
    (h23 : t5_0 = t3_0) →
    (h24 : ((-9223372036854775808 : Int) ≤ t5_0) ∧ (t5_0 ≤ (9223372036854775807 : Int))) →
    (h25 : t6_0 = (List.replicate (4 : Nat) (0 : Int))) →
    (h26 : ((Makoto.Seq.len t6_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t6_0 w0)) ∧ ((Makoto.Seq.get t6_0 w0) ≤ (255 : Int)))))) →
    (h27 : x0_b = ({ f_data := t6_0, f_fill := (7 : Int) } : MakotoPkg.m_main.T_Buf)) →
    (h28 : (((Makoto.Seq.len x0_b.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b.f_data w0)) ∧ ((Makoto.Seq.get x0_b.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b.f_fill) ∧ (x0_b.f_fill ≤ (255 : Int)))) →
    (h29 : x0_b2 = x0_b) →
    (h30 : (((Makoto.Seq.len x0_b2.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b2.f_data w0)) ∧ ((Makoto.Seq.get x0_b2.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b2.f_fill) ∧ (x0_b2.f_fill ≤ (255 : Int)))) →
    (h31 : t7_0 = x0_b2.f_fill) →
    (h32 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (255 : Int))) →
    (h33 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →
    (h34 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x0_b2.f_data)) →
    (h35 : x1_b2 = ({ x0_b2 with f_data := cw20_0 })) →
    (h36 : t8_0 = (0 : Int)) →
    (h37 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h38 : t8_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h39 : t9_0 = (Makoto.Seq.get x1_b2.f_data t8_0)) →
    (h40 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (255 : Int))) →
    (h41 : t12_0 = t9_0) →
    (h42 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →
    (h43 : t10_0 = (3 : Int)) →
    (h44 : ((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int))) →
    (h45 : t10_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h46 : t11_0 = (Makoto.Seq.get x1_b2.f_data t10_0)) →
    (h47 : ((0 : Int) ≤ t11_0) ∧ (t11_0 ≤ (255 : Int))) →
    (h48 : t13_0 = t11_0) →
    (h49 : ((0 : Int) ≤ t13_0) ∧ (t13_0 ≤ (18446744073709551615 : Int))) →
    (h50 : x0_z = ([] : List Int)) →
    (h51 : ((Makoto.Seq.len x0_z) = (0 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (0 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_z w0)) ∧ ((Makoto.Seq.get x0_z w0) ≤ (4294967295 : Int)))))) →
    (h52 : t14_0 = (Makoto.Seq.len x0_z)) →
    (h53 : ((0 : Int) ≤ t14_0) ∧ (t14_0 ≤ (18446744073709551615 : Int))) →
    ((0 : Int) ≤ t14_0) ∧ (t14_0 ≤ (18446744073709551615 : Int))

def G15 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int) (t4_0 : Int) (t3_0 : Int) (t5_0 : Int) (t6_0 : List Int) (x0_b : MakotoPkg.m_main.T_Buf) (x0_b2 : MakotoPkg.m_main.T_Buf) (t7_0 : Int) (cw20_0 : List Int) (x1_b2 : MakotoPkg.m_main.T_Buf) (t8_0 : Int) (t9_0 : Int) (t12_0 : Int) (t10_0 : Int) (t11_0 : Int) (t13_0 : Int) (x0_z : List Int) (t14_0 : Int) (t15_0 : Int) (t16_0 : MakotoPkg.m_main.T_Color) (cr37 : Int) (t17_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    (h19 : t4_0 = t2_0) →
    (h20 : ((-9223372036854775808 : Int) ≤ t4_0) ∧ (t4_0 ≤ (9223372036854775807 : Int))) →
    (h21 : t3_0 = x2_q.f_x) →
    (h22 : ((-2147483648 : Int) ≤ t3_0) ∧ (t3_0 ≤ (2147483647 : Int))) →
    (h23 : t5_0 = t3_0) →
    (h24 : ((-9223372036854775808 : Int) ≤ t5_0) ∧ (t5_0 ≤ (9223372036854775807 : Int))) →
    (h25 : t6_0 = (List.replicate (4 : Nat) (0 : Int))) →
    (h26 : ((Makoto.Seq.len t6_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t6_0 w0)) ∧ ((Makoto.Seq.get t6_0 w0) ≤ (255 : Int)))))) →
    (h27 : x0_b = ({ f_data := t6_0, f_fill := (7 : Int) } : MakotoPkg.m_main.T_Buf)) →
    (h28 : (((Makoto.Seq.len x0_b.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b.f_data w0)) ∧ ((Makoto.Seq.get x0_b.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b.f_fill) ∧ (x0_b.f_fill ≤ (255 : Int)))) →
    (h29 : x0_b2 = x0_b) →
    (h30 : (((Makoto.Seq.len x0_b2.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b2.f_data w0)) ∧ ((Makoto.Seq.get x0_b2.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b2.f_fill) ∧ (x0_b2.f_fill ≤ (255 : Int)))) →
    (h31 : t7_0 = x0_b2.f_fill) →
    (h32 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (255 : Int))) →
    (h33 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →
    (h34 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x0_b2.f_data)) →
    (h35 : x1_b2 = ({ x0_b2 with f_data := cw20_0 })) →
    (h36 : t8_0 = (0 : Int)) →
    (h37 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h38 : t8_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h39 : t9_0 = (Makoto.Seq.get x1_b2.f_data t8_0)) →
    (h40 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (255 : Int))) →
    (h41 : t12_0 = t9_0) →
    (h42 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →
    (h43 : t10_0 = (3 : Int)) →
    (h44 : ((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int))) →
    (h45 : t10_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h46 : t11_0 = (Makoto.Seq.get x1_b2.f_data t10_0)) →
    (h47 : ((0 : Int) ≤ t11_0) ∧ (t11_0 ≤ (255 : Int))) →
    (h48 : t13_0 = t11_0) →
    (h49 : ((0 : Int) ≤ t13_0) ∧ (t13_0 ≤ (18446744073709551615 : Int))) →
    (h50 : x0_z = ([] : List Int)) →
    (h51 : ((Makoto.Seq.len x0_z) = (0 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (0 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_z w0)) ∧ ((Makoto.Seq.get x0_z w0) ≤ (4294967295 : Int)))))) →
    (h52 : t14_0 = (Makoto.Seq.len x0_z)) →
    (h53 : ((0 : Int) ≤ t14_0) ∧ (t14_0 ≤ (18446744073709551615 : Int))) →
    (h54 : t15_0 = t14_0) →
    (h55 : ((0 : Int) ≤ t15_0) ∧ (t15_0 ≤ (18446744073709551615 : Int))) →
    (h56 : t16_0 = MakotoPkg.m_main.T_Color.v_Green) →
    (h57 : ((0 : Int) ≤ cr37) ∧ (cr37 ≤ (255 : Int))) →
    (h58 : t17_0 = cr37) →
    ((0 : Int) ≤ t17_0) ∧ (t17_0 ≤ (18446744073709551615 : Int))

def G16 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int) (t4_0 : Int) (t3_0 : Int) (t5_0 : Int) (t6_0 : List Int) (x0_b : MakotoPkg.m_main.T_Buf) (x0_b2 : MakotoPkg.m_main.T_Buf) (t7_0 : Int) (cw20_0 : List Int) (x1_b2 : MakotoPkg.m_main.T_Buf) (t8_0 : Int) (t9_0 : Int) (t12_0 : Int) (t10_0 : Int) (t11_0 : Int) (t13_0 : Int) (x0_z : List Int) (t14_0 : Int) (t15_0 : Int) (t16_0 : MakotoPkg.m_main.T_Color) (cr37 : Int) (t17_0 : Int) (t18_0 : Int) (t19_0 : MakotoPkg.m_main.T_Color) (cr42 : Int) (t20_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    (h19 : t4_0 = t2_0) →
    (h20 : ((-9223372036854775808 : Int) ≤ t4_0) ∧ (t4_0 ≤ (9223372036854775807 : Int))) →
    (h21 : t3_0 = x2_q.f_x) →
    (h22 : ((-2147483648 : Int) ≤ t3_0) ∧ (t3_0 ≤ (2147483647 : Int))) →
    (h23 : t5_0 = t3_0) →
    (h24 : ((-9223372036854775808 : Int) ≤ t5_0) ∧ (t5_0 ≤ (9223372036854775807 : Int))) →
    (h25 : t6_0 = (List.replicate (4 : Nat) (0 : Int))) →
    (h26 : ((Makoto.Seq.len t6_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t6_0 w0)) ∧ ((Makoto.Seq.get t6_0 w0) ≤ (255 : Int)))))) →
    (h27 : x0_b = ({ f_data := t6_0, f_fill := (7 : Int) } : MakotoPkg.m_main.T_Buf)) →
    (h28 : (((Makoto.Seq.len x0_b.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b.f_data w0)) ∧ ((Makoto.Seq.get x0_b.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b.f_fill) ∧ (x0_b.f_fill ≤ (255 : Int)))) →
    (h29 : x0_b2 = x0_b) →
    (h30 : (((Makoto.Seq.len x0_b2.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b2.f_data w0)) ∧ ((Makoto.Seq.get x0_b2.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b2.f_fill) ∧ (x0_b2.f_fill ≤ (255 : Int)))) →
    (h31 : t7_0 = x0_b2.f_fill) →
    (h32 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (255 : Int))) →
    (h33 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →
    (h34 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x0_b2.f_data)) →
    (h35 : x1_b2 = ({ x0_b2 with f_data := cw20_0 })) →
    (h36 : t8_0 = (0 : Int)) →
    (h37 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h38 : t8_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h39 : t9_0 = (Makoto.Seq.get x1_b2.f_data t8_0)) →
    (h40 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (255 : Int))) →
    (h41 : t12_0 = t9_0) →
    (h42 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →
    (h43 : t10_0 = (3 : Int)) →
    (h44 : ((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int))) →
    (h45 : t10_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h46 : t11_0 = (Makoto.Seq.get x1_b2.f_data t10_0)) →
    (h47 : ((0 : Int) ≤ t11_0) ∧ (t11_0 ≤ (255 : Int))) →
    (h48 : t13_0 = t11_0) →
    (h49 : ((0 : Int) ≤ t13_0) ∧ (t13_0 ≤ (18446744073709551615 : Int))) →
    (h50 : x0_z = ([] : List Int)) →
    (h51 : ((Makoto.Seq.len x0_z) = (0 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (0 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_z w0)) ∧ ((Makoto.Seq.get x0_z w0) ≤ (4294967295 : Int)))))) →
    (h52 : t14_0 = (Makoto.Seq.len x0_z)) →
    (h53 : ((0 : Int) ≤ t14_0) ∧ (t14_0 ≤ (18446744073709551615 : Int))) →
    (h54 : t15_0 = t14_0) →
    (h55 : ((0 : Int) ≤ t15_0) ∧ (t15_0 ≤ (18446744073709551615 : Int))) →
    (h56 : t16_0 = MakotoPkg.m_main.T_Color.v_Green) →
    (h57 : ((0 : Int) ≤ cr37) ∧ (cr37 ≤ (255 : Int))) →
    (h58 : t17_0 = cr37) →
    (h59 : t18_0 = t17_0) →
    (h60 : ((0 : Int) ≤ t18_0) ∧ (t18_0 ≤ (18446744073709551615 : Int))) →
    (h61 : t19_0 = MakotoPkg.m_main.T_Color.v_Blue) →
    (h62 : ((0 : Int) ≤ cr42) ∧ (cr42 ≤ (255 : Int))) →
    (h63 : t20_0 = cr42) →
    ((0 : Int) ≤ t20_0) ∧ (t20_0 ≤ (18446744073709551615 : Int))

def G17 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int) (t4_0 : Int) (t3_0 : Int) (t5_0 : Int) (t6_0 : List Int) (x0_b : MakotoPkg.m_main.T_Buf) (x0_b2 : MakotoPkg.m_main.T_Buf) (t7_0 : Int) (cw20_0 : List Int) (x1_b2 : MakotoPkg.m_main.T_Buf) (t8_0 : Int) (t9_0 : Int) (t12_0 : Int) (t10_0 : Int) (t11_0 : Int) (t13_0 : Int) (x0_z : List Int) (t14_0 : Int) (t15_0 : Int) (t16_0 : MakotoPkg.m_main.T_Color) (cr37 : Int) (t17_0 : Int) (t18_0 : Int) (t19_0 : MakotoPkg.m_main.T_Color) (cr42 : Int) (t20_0 : Int) (t21_0 : Int) (t22_0 : Option Int) (cr47 : Int) (t24_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    (h19 : t4_0 = t2_0) →
    (h20 : ((-9223372036854775808 : Int) ≤ t4_0) ∧ (t4_0 ≤ (9223372036854775807 : Int))) →
    (h21 : t3_0 = x2_q.f_x) →
    (h22 : ((-2147483648 : Int) ≤ t3_0) ∧ (t3_0 ≤ (2147483647 : Int))) →
    (h23 : t5_0 = t3_0) →
    (h24 : ((-9223372036854775808 : Int) ≤ t5_0) ∧ (t5_0 ≤ (9223372036854775807 : Int))) →
    (h25 : t6_0 = (List.replicate (4 : Nat) (0 : Int))) →
    (h26 : ((Makoto.Seq.len t6_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t6_0 w0)) ∧ ((Makoto.Seq.get t6_0 w0) ≤ (255 : Int)))))) →
    (h27 : x0_b = ({ f_data := t6_0, f_fill := (7 : Int) } : MakotoPkg.m_main.T_Buf)) →
    (h28 : (((Makoto.Seq.len x0_b.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b.f_data w0)) ∧ ((Makoto.Seq.get x0_b.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b.f_fill) ∧ (x0_b.f_fill ≤ (255 : Int)))) →
    (h29 : x0_b2 = x0_b) →
    (h30 : (((Makoto.Seq.len x0_b2.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b2.f_data w0)) ∧ ((Makoto.Seq.get x0_b2.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b2.f_fill) ∧ (x0_b2.f_fill ≤ (255 : Int)))) →
    (h31 : t7_0 = x0_b2.f_fill) →
    (h32 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (255 : Int))) →
    (h33 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →
    (h34 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x0_b2.f_data)) →
    (h35 : x1_b2 = ({ x0_b2 with f_data := cw20_0 })) →
    (h36 : t8_0 = (0 : Int)) →
    (h37 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h38 : t8_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h39 : t9_0 = (Makoto.Seq.get x1_b2.f_data t8_0)) →
    (h40 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (255 : Int))) →
    (h41 : t12_0 = t9_0) →
    (h42 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →
    (h43 : t10_0 = (3 : Int)) →
    (h44 : ((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int))) →
    (h45 : t10_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h46 : t11_0 = (Makoto.Seq.get x1_b2.f_data t10_0)) →
    (h47 : ((0 : Int) ≤ t11_0) ∧ (t11_0 ≤ (255 : Int))) →
    (h48 : t13_0 = t11_0) →
    (h49 : ((0 : Int) ≤ t13_0) ∧ (t13_0 ≤ (18446744073709551615 : Int))) →
    (h50 : x0_z = ([] : List Int)) →
    (h51 : ((Makoto.Seq.len x0_z) = (0 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (0 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_z w0)) ∧ ((Makoto.Seq.get x0_z w0) ≤ (4294967295 : Int)))))) →
    (h52 : t14_0 = (Makoto.Seq.len x0_z)) →
    (h53 : ((0 : Int) ≤ t14_0) ∧ (t14_0 ≤ (18446744073709551615 : Int))) →
    (h54 : t15_0 = t14_0) →
    (h55 : ((0 : Int) ≤ t15_0) ∧ (t15_0 ≤ (18446744073709551615 : Int))) →
    (h56 : t16_0 = MakotoPkg.m_main.T_Color.v_Green) →
    (h57 : ((0 : Int) ≤ cr37) ∧ (cr37 ≤ (255 : Int))) →
    (h58 : t17_0 = cr37) →
    (h59 : t18_0 = t17_0) →
    (h60 : ((0 : Int) ≤ t18_0) ∧ (t18_0 ≤ (18446744073709551615 : Int))) →
    (h61 : t19_0 = MakotoPkg.m_main.T_Color.v_Blue) →
    (h62 : ((0 : Int) ≤ cr42) ∧ (cr42 ≤ (255 : Int))) →
    (h63 : t20_0 = cr42) →
    (h64 : t21_0 = t20_0) →
    (h65 : ((0 : Int) ≤ t21_0) ∧ (t21_0 ≤ (18446744073709551615 : Int))) →
    (h66 : t22_0 = (some (5 : Int))) →
    (h67 : ∀ w0 : Int, (t22_0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (255 : Int)))) →
    (h68 : ((0 : Int) ≤ cr47) ∧ (cr47 ≤ (255 : Int))) →
    (h69 : t24_0 = cr47) →
    ((0 : Int) ≤ t24_0) ∧ (t24_0 ≤ (18446744073709551615 : Int))

def G18 : Prop :=
  ∀ (x0_p : MakotoPkg.m_main.T_Point) (x0_q : MakotoPkg.m_main.T_Point) (x0_pc : MakotoPkg.m_main.T_Point) (cw3_0 : MakotoPkg.m_main.T_Point) (x1_pc : MakotoPkg.m_main.T_Point) (cw4_0 : MakotoPkg.m_main.T_Point) (x1_q : MakotoPkg.m_main.T_Point) (t0_0 : Int) (t1_0 : Int) (x2_q : MakotoPkg.m_main.T_Point) (t2_0 : Int) (t4_0 : Int) (t3_0 : Int) (t5_0 : Int) (t6_0 : List Int) (x0_b : MakotoPkg.m_main.T_Buf) (x0_b2 : MakotoPkg.m_main.T_Buf) (t7_0 : Int) (cw20_0 : List Int) (x1_b2 : MakotoPkg.m_main.T_Buf) (t8_0 : Int) (t9_0 : Int) (t12_0 : Int) (t10_0 : Int) (t11_0 : Int) (t13_0 : Int) (x0_z : List Int) (t14_0 : Int) (t15_0 : Int) (t16_0 : MakotoPkg.m_main.T_Color) (cr37 : Int) (t17_0 : Int) (t18_0 : Int) (t19_0 : MakotoPkg.m_main.T_Color) (cr42 : Int) (t20_0 : Int) (t21_0 : Int) (t22_0 : Option Int) (cr47 : Int) (t24_0 : Int) (t26_0 : Int) (t23_0 : Option Int) (cr52 : Int) (t25_0 : Int),
    (h1 : x0_p = ({ f_x := (0 : Int), f_y := (2 : Int) } : MakotoPkg.m_main.T_Point)) →
    (h2 : (((-2147483648 : Int) ≤ x0_p.f_x) ∧ (x0_p.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_p.f_y) ∧ (x0_p.f_y ≤ (2147483647 : Int)))) →
    (h3 : x0_q = x0_p) →
    (h4 : (((-2147483648 : Int) ≤ x0_q.f_x) ∧ (x0_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_q.f_y) ∧ (x0_q.f_y ≤ (2147483647 : Int)))) →
    (h5 : x0_pc = x0_p) →
    (h6 : (((-2147483648 : Int) ≤ x0_pc.f_x) ∧ (x0_pc.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x0_pc.f_y) ∧ (x0_pc.f_y ≤ (2147483647 : Int)))) →
    (h7 : (((-2147483648 : Int) ≤ cw3_0.f_x) ∧ (cw3_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw3_0.f_y) ∧ (cw3_0.f_y ≤ (2147483647 : Int)))) →
    (h8 : x1_pc = cw3_0) →
    (h9 : (((-2147483648 : Int) ≤ cw4_0.f_x) ∧ (cw4_0.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ cw4_0.f_y) ∧ (cw4_0.f_y ≤ (2147483647 : Int)))) →
    (h10 : x1_q = cw4_0) →
    (h11 : t0_0 = x1_q.f_x) →
    (h12 : ((-2147483648 : Int) ≤ t0_0) ∧ (t0_0 ≤ (2147483647 : Int))) →
    (h13 : t1_0 = (t0_0 + (9 : Int))) →
    (h14 : ((-2147483648 : Int) ≤ t1_0) ∧ (t1_0 ≤ (2147483647 : Int))) →
    (h15 : x2_q = ({ x1_q with f_x := t1_0 })) →
    (h16 : (((-2147483648 : Int) ≤ x2_q.f_x) ∧ (x2_q.f_x ≤ (2147483647 : Int))) ∧ (((-2147483648 : Int) ≤ x2_q.f_y) ∧ (x2_q.f_y ≤ (2147483647 : Int)))) →
    (h17 : t2_0 = x1_pc.f_x) →
    (h18 : ((-2147483648 : Int) ≤ t2_0) ∧ (t2_0 ≤ (2147483647 : Int))) →
    (h19 : t4_0 = t2_0) →
    (h20 : ((-9223372036854775808 : Int) ≤ t4_0) ∧ (t4_0 ≤ (9223372036854775807 : Int))) →
    (h21 : t3_0 = x2_q.f_x) →
    (h22 : ((-2147483648 : Int) ≤ t3_0) ∧ (t3_0 ≤ (2147483647 : Int))) →
    (h23 : t5_0 = t3_0) →
    (h24 : ((-9223372036854775808 : Int) ≤ t5_0) ∧ (t5_0 ≤ (9223372036854775807 : Int))) →
    (h25 : t6_0 = (List.replicate (4 : Nat) (0 : Int))) →
    (h26 : ((Makoto.Seq.len t6_0) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t6_0 w0)) ∧ ((Makoto.Seq.get t6_0 w0) ≤ (255 : Int)))))) →
    (h27 : x0_b = ({ f_data := t6_0, f_fill := (7 : Int) } : MakotoPkg.m_main.T_Buf)) →
    (h28 : (((Makoto.Seq.len x0_b.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b.f_data w0)) ∧ ((Makoto.Seq.get x0_b.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b.f_fill) ∧ (x0_b.f_fill ≤ (255 : Int)))) →
    (h29 : x0_b2 = x0_b) →
    (h30 : (((Makoto.Seq.len x0_b2.f_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b2.f_data w0)) ∧ ((Makoto.Seq.get x0_b2.f_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_b2.f_fill) ∧ (x0_b2.f_fill ≤ (255 : Int)))) →
    (h31 : t7_0 = x0_b2.f_fill) →
    (h32 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (255 : Int))) →
    (h33 : ((0 : Int) ≤ (Makoto.Seq.len cw20_0)) ∧ (((Makoto.Seq.len cw20_0) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw20_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw20_0 w0)) ∧ ((Makoto.Seq.get cw20_0 w0) ≤ (255 : Int))))))) →
    (h34 : (Makoto.Seq.len cw20_0) = (Makoto.Seq.len x0_b2.f_data)) →
    (h35 : x1_b2 = ({ x0_b2 with f_data := cw20_0 })) →
    (h36 : t8_0 = (0 : Int)) →
    (h37 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h38 : t8_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h39 : t9_0 = (Makoto.Seq.get x1_b2.f_data t8_0)) →
    (h40 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (255 : Int))) →
    (h41 : t12_0 = t9_0) →
    (h42 : ((0 : Int) ≤ t12_0) ∧ (t12_0 ≤ (18446744073709551615 : Int))) →
    (h43 : t10_0 = (3 : Int)) →
    (h44 : ((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int))) →
    (h45 : t10_0 < (Makoto.Seq.len x1_b2.f_data)) →
    (h46 : t11_0 = (Makoto.Seq.get x1_b2.f_data t10_0)) →
    (h47 : ((0 : Int) ≤ t11_0) ∧ (t11_0 ≤ (255 : Int))) →
    (h48 : t13_0 = t11_0) →
    (h49 : ((0 : Int) ≤ t13_0) ∧ (t13_0 ≤ (18446744073709551615 : Int))) →
    (h50 : x0_z = ([] : List Int)) →
    (h51 : ((Makoto.Seq.len x0_z) = (0 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (0 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_z w0)) ∧ ((Makoto.Seq.get x0_z w0) ≤ (4294967295 : Int)))))) →
    (h52 : t14_0 = (Makoto.Seq.len x0_z)) →
    (h53 : ((0 : Int) ≤ t14_0) ∧ (t14_0 ≤ (18446744073709551615 : Int))) →
    (h54 : t15_0 = t14_0) →
    (h55 : ((0 : Int) ≤ t15_0) ∧ (t15_0 ≤ (18446744073709551615 : Int))) →
    (h56 : t16_0 = MakotoPkg.m_main.T_Color.v_Green) →
    (h57 : ((0 : Int) ≤ cr37) ∧ (cr37 ≤ (255 : Int))) →
    (h58 : t17_0 = cr37) →
    (h59 : t18_0 = t17_0) →
    (h60 : ((0 : Int) ≤ t18_0) ∧ (t18_0 ≤ (18446744073709551615 : Int))) →
    (h61 : t19_0 = MakotoPkg.m_main.T_Color.v_Blue) →
    (h62 : ((0 : Int) ≤ cr42) ∧ (cr42 ≤ (255 : Int))) →
    (h63 : t20_0 = cr42) →
    (h64 : t21_0 = t20_0) →
    (h65 : ((0 : Int) ≤ t21_0) ∧ (t21_0 ≤ (18446744073709551615 : Int))) →
    (h66 : t22_0 = (some (5 : Int))) →
    (h67 : ∀ w0 : Int, (t22_0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (255 : Int)))) →
    (h68 : ((0 : Int) ≤ cr47) ∧ (cr47 ≤ (255 : Int))) →
    (h69 : t24_0 = cr47) →
    (h70 : t26_0 = t24_0) →
    (h71 : ((0 : Int) ≤ t26_0) ∧ (t26_0 ≤ (18446744073709551615 : Int))) →
    (h72 : t23_0 = (none : Option Int)) →
    (h73 : ∀ w0 : Int, (t23_0 = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (255 : Int)))) →
    (h74 : ((0 : Int) ≤ cr52) ∧ (cr52 ≤ (255 : Int))) →
    (h75 : t25_0 = cr52) →
    ((0 : Int) ≤ t25_0) ∧ (t25_0 ≤ (18446744073709551615 : Int))

end MakotoPkg.Goals
