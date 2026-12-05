import Makoto.Proof.Auto
import Makoto.Proof.Termination

namespace MakotoPkg

noncomputable section

def m_ledger.sf_sum (x0_s : List Int) : Int :=
  @dite Int (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int))))) (Classical.propDecidable _) (fun g0 => if c1 : (Makoto.Seq.len x0_s) = (0 : Int) then (0 : Int) else ((MakotoPkg.m_ledger.sf_sum (Makoto.Seq.subrange x0_s (0 : Int) ((Makoto.Seq.len x0_s) - (1 : Int)))) + (Makoto.Seq.get x0_s ((Makoto.Seq.len x0_s) - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((Makoto.Seq.len x0_s) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end

namespace Goals

def G1 : Prop :=
  ∀ (x0_ledger : List Int) (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Bool) (t5_0 : Int) (t6_0 : Bool) (t7_0 : Int) (t8_0 : Int) (x1_ledger : List Int) (t9_0 : Int) (t10_0 : Int) (x2_ledger : List Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_ledger)) ∧ (((Makoto.Seq.len x0_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x0_ledger w0)) ∧ ((Makoto.Seq.get x0_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h5 : x0_from < (Makoto.Seq.len x0_ledger)) →
    (h6 : x0_to < (Makoto.Seq.len x0_ledger)) →
    (h7 : x0_from ≠ x0_to) →
    (h8 : t0_0 = x0_from) →
    (h9 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h10 : t0_0 < (Makoto.Seq.len x0_ledger)) →
    (h11 : t1_0 = (Makoto.Seq.get x0_ledger t0_0)) →
    (h12 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h13 : t2_0 = x0_to) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x0_ledger)) →
    (h16 : t3_0 = (Makoto.Seq.get x0_ledger t2_0)) →
    (h17 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t4_0 = (decide (t1_0 < x0_amount))) →
    (h19 : t4_0 = false) →
    (h20 : t5_0 = ((18446744073709551615 : Int) - t3_0)) →
    (h21 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (18446744073709551615 : Int))) →
    (h22 : t6_0 = (decide (t5_0 < x0_amount))) →
    (h23 : t6_0 = false) →
    (h24 : t7_0 = x0_from) →
    (h25 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (18446744073709551615 : Int))) →
    (h26 : t7_0 < (Makoto.Seq.len x0_ledger)) →
    (h27 : t8_0 = (t1_0 - x0_amount)) →
    (h28 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h29 : x1_ledger = (Makoto.Seq.update x0_ledger t7_0 t8_0)) →
    (h30 : ((0 : Int) ≤ (Makoto.Seq.len x1_ledger)) ∧ (((Makoto.Seq.len x1_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x1_ledger w0)) ∧ ((Makoto.Seq.get x1_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (h31 : t9_0 = x0_to) →
    (h32 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (18446744073709551615 : Int))) →
    (h33 : t9_0 < (Makoto.Seq.len x1_ledger)) →
    (h34 : t10_0 = (t3_0 + x0_amount)) →
    (h35 : ((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int))) →
    (h36 : x2_ledger = (Makoto.Seq.update x1_ledger t9_0 t10_0)) →
    (h37 : ((0 : Int) ≤ (Makoto.Seq.len x2_ledger)) ∧ (((Makoto.Seq.len x2_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x2_ledger w0)) ∧ ((Makoto.Seq.get x2_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (True ↔ ((x0_amount ≤ (Makoto.Seq.get x0_ledger x0_from)) ∧ (((Makoto.Seq.get x0_ledger x0_to) + x0_amount) ≤ (18446744073709551615 : Int)))) ∧ ((True → (((Makoto.Seq.get x2_ledger x0_from) = ((Makoto.Seq.get x0_ledger x0_from) - x0_amount)) ∧ ((Makoto.Seq.get x2_ledger x0_to) = ((Makoto.Seq.get x0_ledger x0_to) + x0_amount)))) ∧ (((¬ True) → (x2_ledger = x0_ledger)) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_ledger))) → (((b0_i ≠ x0_from) ∧ (b0_i ≠ x0_to)) → ((Makoto.Seq.get x2_ledger b0_i) = (Makoto.Seq.get x0_ledger b0_i))))))

def G2 : Prop :=
  ∀ (x0_ledger : List Int) (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Bool) (t5_0 : Int) (t6_0 : Bool) (t7_0 : Int) (t8_0 : Int) (x1_ledger : List Int) (t9_0 : Int) (t10_0 : Int) (x2_ledger : List Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_ledger)) ∧ (((Makoto.Seq.len x0_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x0_ledger w0)) ∧ ((Makoto.Seq.get x0_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h5 : x0_from < (Makoto.Seq.len x0_ledger)) →
    (h6 : x0_to < (Makoto.Seq.len x0_ledger)) →
    (h7 : x0_from ≠ x0_to) →
    (h8 : t0_0 = x0_from) →
    (h9 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h10 : t0_0 < (Makoto.Seq.len x0_ledger)) →
    (h11 : t1_0 = (Makoto.Seq.get x0_ledger t0_0)) →
    (h12 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h13 : t2_0 = x0_to) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x0_ledger)) →
    (h16 : t3_0 = (Makoto.Seq.get x0_ledger t2_0)) →
    (h17 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t4_0 = (decide (t1_0 < x0_amount))) →
    (h19 : t4_0 = false) →
    (h20 : t5_0 = ((18446744073709551615 : Int) - t3_0)) →
    (h21 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (18446744073709551615 : Int))) →
    (h22 : t6_0 = (decide (t5_0 < x0_amount))) →
    (h23 : t6_0 = false) →
    (h24 : t7_0 = x0_from) →
    (h25 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (18446744073709551615 : Int))) →
    (h26 : t7_0 < (Makoto.Seq.len x0_ledger)) →
    (h27 : t8_0 = (t1_0 - x0_amount)) →
    (h28 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h29 : x1_ledger = (Makoto.Seq.update x0_ledger t7_0 t8_0)) →
    (h30 : ((0 : Int) ≤ (Makoto.Seq.len x1_ledger)) ∧ (((Makoto.Seq.len x1_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x1_ledger w0)) ∧ ((Makoto.Seq.get x1_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (h31 : t9_0 = x0_to) →
    (h32 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (18446744073709551615 : Int))) →
    (h33 : t9_0 < (Makoto.Seq.len x1_ledger)) →
    (h34 : t10_0 = (t3_0 + x0_amount)) →
    (h35 : ((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int))) →
    (h36 : x2_ledger = (Makoto.Seq.update x1_ledger t9_0 t10_0)) →
    (h37 : ((0 : Int) ≤ (Makoto.Seq.len x2_ledger)) ∧ (((Makoto.Seq.len x2_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x2_ledger w0)) ∧ ((Makoto.Seq.get x2_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (MakotoPkg.m_ledger.sf_sum x2_ledger) = (MakotoPkg.m_ledger.sf_sum x0_ledger)

def G3 : Prop :=
  ∀ (x0_ledger : List Int) (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_ledger)) ∧ (((Makoto.Seq.len x0_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x0_ledger w0)) ∧ ((Makoto.Seq.get x0_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h5 : x0_from < (Makoto.Seq.len x0_ledger)) →
    (h6 : x0_to < (Makoto.Seq.len x0_ledger)) →
    (h7 : x0_from ≠ x0_to) →
    (h8 : t0_0 = x0_from) →
    (h9 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h10 : t0_0 < (Makoto.Seq.len x0_ledger)) →
    (h11 : t1_0 = (Makoto.Seq.get x0_ledger t0_0)) →
    (h12 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h13 : t2_0 = x0_to) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x0_ledger)) →
    (h16 : t3_0 = (Makoto.Seq.get x0_ledger t2_0)) →
    (h17 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t4_0 = (decide (t1_0 < x0_amount))) →
    (h19 : t4_0 = true) →
    (False ↔ ((x0_amount ≤ (Makoto.Seq.get x0_ledger x0_from)) ∧ (((Makoto.Seq.get x0_ledger x0_to) + x0_amount) ≤ (18446744073709551615 : Int)))) ∧ ((False → (((Makoto.Seq.get x0_ledger x0_from) = ((Makoto.Seq.get x0_ledger x0_from) - x0_amount)) ∧ ((Makoto.Seq.get x0_ledger x0_to) = ((Makoto.Seq.get x0_ledger x0_to) + x0_amount)))) ∧ (((¬ False) → (x0_ledger = x0_ledger)) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_ledger))) → (((b0_i ≠ x0_from) ∧ (b0_i ≠ x0_to)) → ((Makoto.Seq.get x0_ledger b0_i) = (Makoto.Seq.get x0_ledger b0_i))))))

def G4 : Prop :=
  ((True ↔ (((3 : Int) ≤ (Makoto.Seq.get ([(10 : Int), (1 : Int)] : List Int) (0 : Int))) ∧ (((Makoto.Seq.get ([(10 : Int), (1 : Int)] : List Int) (1 : Int)) + (3 : Int)) ≤ (18446744073709551615 : Int)))) ∧ ((True → (((Makoto.Seq.get ([(7 : Int), (4 : Int)] : List Int) (0 : Int)) = ((Makoto.Seq.get ([(10 : Int), (1 : Int)] : List Int) (0 : Int)) - (3 : Int))) ∧ ((Makoto.Seq.get ([(7 : Int), (4 : Int)] : List Int) (1 : Int)) = ((Makoto.Seq.get ([(10 : Int), (1 : Int)] : List Int) (1 : Int)) + (3 : Int))))) ∧ (((¬ True) → (([(7 : Int), (4 : Int)] : List Int) = ([(10 : Int), (1 : Int)] : List Int))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len ([(10 : Int), (1 : Int)] : List Int)))) → (((b0_i ≠ (0 : Int)) ∧ (b0_i ≠ (1 : Int))) → ((Makoto.Seq.get ([(7 : Int), (4 : Int)] : List Int) b0_i) = (Makoto.Seq.get ([(10 : Int), (1 : Int)] : List Int) b0_i))))))) ∧ ((MakotoPkg.m_ledger.sf_sum ([(7 : Int), (4 : Int)] : List Int)) = (MakotoPkg.m_ledger.sf_sum ([(10 : Int), (1 : Int)] : List Int)))

def G5 : Prop :=
  ¬ (((True ↔ (((3 : Int) ≤ (Makoto.Seq.get ([(10 : Int), (1 : Int)] : List Int) (0 : Int))) ∧ (((Makoto.Seq.get ([(10 : Int), (1 : Int)] : List Int) (1 : Int)) + (3 : Int)) ≤ (18446744073709551615 : Int)))) ∧ ((True → (((Makoto.Seq.get ([(7 : Int), (5 : Int)] : List Int) (0 : Int)) = ((Makoto.Seq.get ([(10 : Int), (1 : Int)] : List Int) (0 : Int)) - (3 : Int))) ∧ ((Makoto.Seq.get ([(7 : Int), (5 : Int)] : List Int) (1 : Int)) = ((Makoto.Seq.get ([(10 : Int), (1 : Int)] : List Int) (1 : Int)) + (3 : Int))))) ∧ (((¬ True) → (([(7 : Int), (5 : Int)] : List Int) = ([(10 : Int), (1 : Int)] : List Int))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len ([(10 : Int), (1 : Int)] : List Int)))) → (((b0_i ≠ (0 : Int)) ∧ (b0_i ≠ (1 : Int))) → ((Makoto.Seq.get ([(7 : Int), (5 : Int)] : List Int) b0_i) = (Makoto.Seq.get ([(10 : Int), (1 : Int)] : List Int) b0_i))))))) ∧ ((MakotoPkg.m_ledger.sf_sum ([(7 : Int), (5 : Int)] : List Int)) = (MakotoPkg.m_ledger.sf_sum ([(10 : Int), (1 : Int)] : List Int))))

def G6 : Prop :=
  ∀ (x0_ledger : List Int) (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Bool) (t5_0 : Int) (t6_0 : Bool) (t7_0 : Int) (t8_0 : Int) (x1_ledger : List Int) (t9_0 : Int) (t10_0 : Int) (t11_0 : Int) (x2_ledger : List Int),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_ledger)) ∧ (((Makoto.Seq.len x0_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x0_ledger w0)) ∧ ((Makoto.Seq.get x0_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h5 : x0_from < (Makoto.Seq.len x0_ledger)) →
    (h6 : x0_to < (Makoto.Seq.len x0_ledger)) →
    (h7 : x0_from ≠ x0_to) →
    (h8 : t0_0 = x0_from) →
    (h9 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h10 : t0_0 < (Makoto.Seq.len x0_ledger)) →
    (h11 : t1_0 = (Makoto.Seq.get x0_ledger t0_0)) →
    (h12 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h13 : t2_0 = x0_to) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x0_ledger)) →
    (h16 : t3_0 = (Makoto.Seq.get x0_ledger t2_0)) →
    (h17 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t4_0 = (decide (t1_0 < x0_amount))) →
    (h19 : t4_0 = false) →
    (h20 : t5_0 = ((18446744073709551615 : Int) - t3_0)) →
    (h21 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (18446744073709551615 : Int))) →
    (h22 : t6_0 = (decide (t5_0 < x0_amount))) →
    (h23 : t6_0 = false) →
    (h24 : t7_0 = x0_from) →
    (h25 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (18446744073709551615 : Int))) →
    (h26 : t7_0 < (Makoto.Seq.len x0_ledger)) →
    (h27 : t8_0 = (t1_0 - x0_amount)) →
    (h28 : ((0 : Int) ≤ t8_0) ∧ (t8_0 ≤ (18446744073709551615 : Int))) →
    (h29 : x1_ledger = (Makoto.Seq.update x0_ledger t7_0 t8_0)) →
    (h30 : ((0 : Int) ≤ (Makoto.Seq.len x1_ledger)) ∧ (((Makoto.Seq.len x1_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x1_ledger w0)) ∧ ((Makoto.Seq.get x1_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (h31 : t9_0 = x0_to) →
    (h32 : ((0 : Int) ≤ t9_0) ∧ (t9_0 ≤ (18446744073709551615 : Int))) →
    (h33 : t9_0 < (Makoto.Seq.len x1_ledger)) →
    (h34 : t10_0 = (x0_amount + (1 : Int))) →
    (h35 : ((0 : Int) ≤ t10_0) ∧ (t10_0 ≤ (18446744073709551615 : Int))) →
    (h36 : t11_0 = (t3_0 + t10_0)) →
    (h37 : ((0 : Int) ≤ t11_0) ∧ (t11_0 ≤ (18446744073709551615 : Int))) →
    (h38 : x2_ledger = (Makoto.Seq.update x1_ledger t9_0 t11_0)) →
    (h39 : ((0 : Int) ≤ (Makoto.Seq.len x2_ledger)) ∧ (((Makoto.Seq.len x2_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x2_ledger w0)) ∧ ((Makoto.Seq.get x2_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (MakotoPkg.m_ledger.sf_sum x2_ledger) = (MakotoPkg.m_ledger.sf_sum x0_ledger)

def G7 : Prop :=
  ∀ (x0_ledger : List Int) (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Bool) (t5_0 : Int) (t6_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_ledger)) ∧ (((Makoto.Seq.len x0_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x0_ledger w0)) ∧ ((Makoto.Seq.get x0_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h5 : x0_from < (Makoto.Seq.len x0_ledger)) →
    (h6 : x0_to < (Makoto.Seq.len x0_ledger)) →
    (h7 : x0_from ≠ x0_to) →
    (h8 : t0_0 = x0_from) →
    (h9 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h10 : t0_0 < (Makoto.Seq.len x0_ledger)) →
    (h11 : t1_0 = (Makoto.Seq.get x0_ledger t0_0)) →
    (h12 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h13 : t2_0 = x0_to) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x0_ledger)) →
    (h16 : t3_0 = (Makoto.Seq.get x0_ledger t2_0)) →
    (h17 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t4_0 = (decide (t1_0 < x0_amount))) →
    (h19 : t4_0 = false) →
    (h20 : t5_0 = ((18446744073709551615 : Int) - t3_0)) →
    (h21 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (18446744073709551615 : Int))) →
    (h22 : t6_0 = (decide (t5_0 < x0_amount))) →
    (h23 : t6_0 = true) →
    (False ↔ ((x0_amount ≤ (Makoto.Seq.get x0_ledger x0_from)) ∧ (((Makoto.Seq.get x0_ledger x0_to) + x0_amount) ≤ (18446744073709551615 : Int)))) ∧ ((False → (((Makoto.Seq.get x0_ledger x0_from) = ((Makoto.Seq.get x0_ledger x0_from) - x0_amount)) ∧ ((Makoto.Seq.get x0_ledger x0_to) = ((Makoto.Seq.get x0_ledger x0_to) + x0_amount)))) ∧ (((¬ False) → (x0_ledger = x0_ledger)) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x0_ledger))) → (((b0_i ≠ x0_from) ∧ (b0_i ≠ x0_to)) → ((Makoto.Seq.get x0_ledger b0_i) = (Makoto.Seq.get x0_ledger b0_i))))))

def G8 : Prop :=
  ∀ (x0_ledger : List Int) (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_ledger)) ∧ (((Makoto.Seq.len x0_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x0_ledger w0)) ∧ ((Makoto.Seq.get x0_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h5 : x0_from < (Makoto.Seq.len x0_ledger)) →
    (h6 : x0_to < (Makoto.Seq.len x0_ledger)) →
    (h7 : x0_from ≠ x0_to) →
    (h8 : t0_0 = x0_from) →
    (h9 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h10 : t0_0 < (Makoto.Seq.len x0_ledger)) →
    (h11 : t1_0 = (Makoto.Seq.get x0_ledger t0_0)) →
    (h12 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h13 : t2_0 = x0_to) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x0_ledger)) →
    (h16 : t3_0 = (Makoto.Seq.get x0_ledger t2_0)) →
    (h17 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t4_0 = (decide (t1_0 < x0_amount))) →
    (h19 : t4_0 = true) →
    (MakotoPkg.m_ledger.sf_sum x0_ledger) = (MakotoPkg.m_ledger.sf_sum x0_ledger)

def G9 : Prop :=
  ∀ (x0_ledger : List Int) (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Bool) (t5_0 : Int) (t6_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_ledger)) ∧ (((Makoto.Seq.len x0_ledger) ≤ (65535 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_ledger)) → (((0 : Int) ≤ (Makoto.Seq.get x0_ledger w0)) ∧ ((Makoto.Seq.get x0_ledger w0) ≤ (18446744073709551615 : Int))))))) →
    (h2 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h5 : x0_from < (Makoto.Seq.len x0_ledger)) →
    (h6 : x0_to < (Makoto.Seq.len x0_ledger)) →
    (h7 : x0_from ≠ x0_to) →
    (h8 : t0_0 = x0_from) →
    (h9 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h10 : t0_0 < (Makoto.Seq.len x0_ledger)) →
    (h11 : t1_0 = (Makoto.Seq.get x0_ledger t0_0)) →
    (h12 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h13 : t2_0 = x0_to) →
    (h14 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h15 : t2_0 < (Makoto.Seq.len x0_ledger)) →
    (h16 : t3_0 = (Makoto.Seq.get x0_ledger t2_0)) →
    (h17 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h18 : t4_0 = (decide (t1_0 < x0_amount))) →
    (h19 : t4_0 = false) →
    (h20 : t5_0 = ((18446744073709551615 : Int) - t3_0)) →
    (h21 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (18446744073709551615 : Int))) →
    (h22 : t6_0 = (decide (t5_0 < x0_amount))) →
    (h23 : t6_0 = true) →
    (MakotoPkg.m_ledger.sf_sum x0_ledger) = (MakotoPkg.m_ledger.sf_sum x0_ledger)

def G10 : Prop :=
  ∀ (x0_s : List Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int))))) →
    (h2 : ¬ ((Makoto.Seq.len x0_s) = (0 : Int))) →
    ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len (Makoto.Seq.subrange x0_s (0 : Int) ((Makoto.Seq.len x0_s) - (1 : Int))))) → (((0 : Int) ≤ (Makoto.Seq.get (Makoto.Seq.subrange x0_s (0 : Int) ((Makoto.Seq.len x0_s) - (1 : Int))) w0)) ∧ ((Makoto.Seq.get (Makoto.Seq.subrange x0_s (0 : Int) ((Makoto.Seq.len x0_s) - (1 : Int))) w0) ≤ (18446744073709551615 : Int))))

end Goals
end MakotoPkg

namespace LedgerEvidence

open MakotoPkg.Goals

open Makoto.Seq MakotoPkg.m_ledger

private abbrev Valid (s : List Int) : Prop :=
  ∀ i : Int, 0 ≤ i → i < len s → 0 ≤ get s i ∧ get s i ≤ 18446744073709551615

private theorem valid_of_mem (s : List Int)
    (h : ∀ a ∈ s, 0 ≤ a ∧ a ≤ 18446744073709551615) : Valid s := by
  intro i hlo hi
  rw [get_eq_getElem s hlo hi]
  exact h _ (List.getElem_mem _)

private theorem sum_push (s : List Int) (v : Int) (h : Valid (push s v)) :
    sf_sum (push s v) = sf_sum s + v := by
  rw [sf_sum, dif_pos h]
  have hp : len (push s v) ≠ 0 := by rw [len_push]; have := len_nonneg s; omega
  rw [dif_neg hp, len_push, Int.add_sub_cancel, get_push_last]
  have pref : subrange (push s v) 0 (len s) = s := by
    simpa only [subrange, push, len, Int.toNat_zero, List.drop_zero, Int.toNat_natCast,
      Nat.sub_zero] using (List.take_append_length (l₁ := s) (l₂ := [v]))
  rw [pref]

private theorem sum_eq_list_sum (s : List Int) (h : Valid s) : sf_sum s = s.sum := by
  have rev_sum (t : List Int) : Valid t.reverse → sf_sum t.reverse = t.reverse.sum := by
    induction t with
    | nil =>
      intro hw
      simp only [List.reverse_nil] at hw ⊢
      rw [sf_sum, dif_pos hw]
      rfl
    | cons v t ih =>
      rw [List.reverse_cons]
      intro hw
      change Valid (push t.reverse v) at hw
      have hpre : Valid t.reverse := by
        intro i hlo hi
        have := hw i hlo (by rw [len_push]; omega)
        simpa only [get_push_prefix _ _ hi] using this
      change sf_sum (push t.reverse v) = (t.reverse ++ [v]).sum
      rw [sum_push _ _ hw, ih hpre, List.sum_append_int]
      simp
  simpa using rev_sum s.reverse (by simpa using h)

private theorem sum_set (s : List Int) (i : Nat) (v : Int) (hi : i < s.length) :
    (s.set i v).sum = s.sum - s.getD i 0 + v := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have hi' : i < s.length := by simpa using hi
      rw [List.set_cons_succ, List.sum_cons, List.sum_cons, List.getD_cons_succ, ih i hi']
      omega

private theorem sum_update (s : List Int) (i v : Int) (h₀ : 0 ≤ i) (hi : i < len s)
    (hs : Valid s) (hu : Valid (update s i v)) :
    sf_sum (update s i v) = sf_sum s - get s i + v := by
  rw [sum_eq_list_sum _ hu, sum_eq_list_sum _ hs]
  simp only [update, Makoto.Seq.get, if_pos h₀]
  apply sum_set
  unfold len at hi
  omega

-- Automatic proofs

theorem slotsAndFrame : G1 := by unfold G1; ukehi_auto

theorem insufficientFunds : G3 := by unfold G3; ukehi_auto

theorem creditOverflow : G7 := by unfold G7; ukehi_auto

theorem insufficientSum : G8 := by unfold G8; ukehi_auto

theorem overflowSum : G9 := by unfold G9; ukehi_auto

theorem negativeExample : G5 := by unfold G5; ukehi_auto

theorem recursiveCallDomain : G10 := by unfold G10; ukehi_auto

-- Explicit proofs

theorem sumConserved : G2 := by
  unfold G2
  intro x0_ledger x0_from x0_to x0_amount t0_0 t1_0 t2_0 t3_0 t4_0 t5_0 t6_0 t7_0 t8_0 x1_ledger t9_0 t10_0 x2_ledger h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37
  have initial : Valid x0_ledger := h1.2.2
  have debited : Valid x1_ledger := h30.2.2
  have credited : Valid x2_ledger := h37.2.2
  subst t0_0 t2_0 t1_0 t3_0 t7_0 t8_0 x1_ledger t9_0 t10_0 x2_ledger
  rw [sum_update _ x0_to _ h3.1 (by simpa only [len_update] using h6) debited credited,
      sum_update _ x0_from _ h2.1 h5 initial debited, get_update_miss _ _ h7]
  omega

theorem positiveExample : G4 := by
  unfold G4
  have h₁ : Valid [7, 4] := valid_of_mem _ (by simp)
  have h₂ : Valid [10, 1] := valid_of_mem _ (by simp)
  rw [sum_eq_list_sum _ h₁, sum_eq_list_sum _ h₂]
  ukehi_auto

-- Rejected mutation

theorem rejectExtraCredit : ¬ G6 := by
  fail_if_success have : G6 := by unfold G6; ukehi_auto
  intro claimed
  have hv (s : List Int) (h : ∀ a ∈ s, 0 ≤ a ∧ a ≤ 18446744073709551615) :
      Valid s := valid_of_mem _ h
  have init := hv [10, 1] (by simp)
  have deb := hv [7, 1] (by simp)
  have cred := hv [7, 5] (by simp)
  have impossible : sf_sum [7, 5] = sf_sum [10, 1] := by
    apply claimed [10, 1] 0 1 3 0 10 1 1 false 18446744073709551614 false 0 7 [7, 1] 1 4 5 [7, 5]
    all_goals first | decide | exact ⟨by decide, by decide, init⟩ | exact ⟨by decide, by decide, deb⟩ | exact ⟨by decide, by decide, cred⟩
  rw [sum_eq_list_sum _ cred, sum_eq_list_sum _ init] at impossible
  contradiction

end LedgerEvidence
