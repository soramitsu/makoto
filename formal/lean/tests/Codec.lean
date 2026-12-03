import Makoto.Proof.Auto

namespace MakotoPkg

noncomputable section

def m_codec.sf_encode_spec (x0_x : Int) : List Int :=
  ([(Makoto.band (16 : Nat) false x0_x (255 : Int)), (x0_x / (256 : Int))] : List Int)

def m_codec.sf_decode_spec (x0_b : List Int) : Int :=
  Makoto.bor (16 : Nat) false ((Makoto.Seq.get x0_b (1 : Int)) * (256 : Int)) (Makoto.Seq.get x0_b (0 : Int))

def m_caller.sf_round_trip (x0_x : Int) : Int :=
  MakotoPkg.m_codec.sf_decode_spec (MakotoPkg.m_codec.sf_encode_spec x0_x)

end

namespace Goals

def G1 : Prop :=
  ∀ (x0_x : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : List Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (65535 : Int))) →
    (h2 : t0_0 = (Makoto.band (16 : Nat) false x0_x (255 : Int))) →
    (h3 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (65535 : Int))) →
    (h4 : t1_0 = t0_0) →
    (h5 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (255 : Int))) →
    (h6 : t2_0 = (x0_x / (256 : Int))) →
    (h7 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (65535 : Int))) →
    (h8 : t3_0 = t2_0) →
    (h9 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (255 : Int))) →
    (h10 : t4_0 = ([t1_0, t3_0] : List Int)) →
    (h11 : ((Makoto.Seq.len t4_0) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get t4_0 w0)) ∧ ((Makoto.Seq.get t4_0 w0) ≤ (255 : Int)))))) →
    t4_0 = (MakotoPkg.m_codec.sf_encode_spec x0_x)

def G2 : Prop :=
  ∀ (x0_b : List Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Int) (t5_0 : Int) (t6_0 : Int) (t7_0 : Int),
    (h1 : ((Makoto.Seq.len x0_b) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
    (h2 : t0_0 = (1 : Int)) →
    (h3 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 < (Makoto.Seq.len x0_b)) →
    (h5 : t1_0 = (Makoto.Seq.get x0_b t0_0)) →
    (h6 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (255 : Int))) →
    (h7 : t2_0 = t1_0) →
    (h8 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (65535 : Int))) →
    (h9 : t3_0 = (t2_0 * (256 : Int))) →
    (h10 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (65535 : Int))) →
    (h11 : t4_0 = (0 : Int)) →
    (h12 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h13 : t4_0 < (Makoto.Seq.len x0_b)) →
    (h14 : t5_0 = (Makoto.Seq.get x0_b t4_0)) →
    (h15 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (255 : Int))) →
    (h16 : t6_0 = t5_0) →
    (h17 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (65535 : Int))) →
    (h18 : t7_0 = (Makoto.bor (16 : Nat) false t3_0 t6_0)) →
    (h19 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (65535 : Int))) →
    t7_0 = (MakotoPkg.m_codec.sf_decode_spec x0_b)

def G3 : Prop :=
  ∀ (x0_x : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (65535 : Int))) →
    (MakotoPkg.m_codec.sf_decode_spec (MakotoPkg.m_codec.sf_encode_spec x0_x)) = x0_x

def G4 : Prop :=
  ∀ (x0_b : List Int),
    (h1 : ((Makoto.Seq.len x0_b) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
    (MakotoPkg.m_codec.sf_encode_spec (MakotoPkg.m_codec.sf_decode_spec x0_b)) = x0_b

def G5 : Prop :=
  ∀ (x0_x : Int) (t0_0 : Int) (cr1 : List Int) (t1_0 : List Int) (cr2 : Int) (t2_0 : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (65535 : Int))) →
    (h2 : t0_0 = x0_x) →
    (h3 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (65535 : Int))) →
    (h4 : ((Makoto.Seq.len cr1) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get cr1 w0)) ∧ ((Makoto.Seq.get cr1 w0) ≤ (255 : Int)))))) →
    (h5 : cr1 = (MakotoPkg.m_codec.sf_encode_spec t0_0)) →
    (h6 : t1_0 = cr1) →
    (h7 : ((0 : Int) ≤ cr2) ∧ (cr2 ≤ (65535 : Int))) →
    (h8 : cr2 = (MakotoPkg.m_codec.sf_decode_spec t1_0)) →
    (h9 : t2_0 = cr2) →
    (h10 : (MakotoPkg.m_caller.sf_round_trip x0_x) = x0_x) →
    t2_0 = x0_x

def G6 : Prop :=
  ([(52 : Int), (18 : Int)] : List Int) = (MakotoPkg.m_codec.sf_encode_spec (4660 : Int))

def G7 : Prop :=
  ¬ (([(18 : Int), (52 : Int)] : List Int) = (MakotoPkg.m_codec.sf_encode_spec (4660 : Int)))

def G8 : Prop :=
  (4660 : Int) = (MakotoPkg.m_codec.sf_decode_spec ([(52 : Int), (18 : Int)] : List Int))

def G9 : Prop :=
  ¬ ((13330 : Int) = (MakotoPkg.m_codec.sf_decode_spec ([(52 : Int), (18 : Int)] : List Int)))

def G10 : Prop :=
  ∀ (x0_b : List Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int) (t3_0 : Int) (t4_0 : Int) (t5_0 : Int) (t6_0 : Int) (t7_0 : Int),
    (h1 : ((Makoto.Seq.len x0_b) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
    (h2 : t0_0 = (0 : Int)) →
    (h3 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 < (Makoto.Seq.len x0_b)) →
    (h5 : t1_0 = (Makoto.Seq.get x0_b t0_0)) →
    (h6 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (255 : Int))) →
    (h7 : t2_0 = t1_0) →
    (h8 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (65535 : Int))) →
    (h9 : t3_0 = (t2_0 * (256 : Int))) →
    (h10 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (65535 : Int))) →
    (h11 : t4_0 = (1 : Int)) →
    (h12 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h13 : t4_0 < (Makoto.Seq.len x0_b)) →
    (h14 : t5_0 = (Makoto.Seq.get x0_b t4_0)) →
    (h15 : ((0 : Int) ≤ t5_0) ∧ (t5_0 ≤ (255 : Int))) →
    (h16 : t6_0 = t5_0) →
    (h17 : ((0 : Int) ≤ t6_0) ∧ (t6_0 ≤ (65535 : Int))) →
    (h18 : t7_0 = (Makoto.bor (16 : Nat) false t3_0 t6_0)) →
    (h19 : ((0 : Int) ≤ t7_0) ∧ (t7_0 ≤ (65535 : Int))) →
    t7_0 = (MakotoPkg.m_codec.sf_decode_spec x0_b)

end Goals
end MakotoPkg

namespace CodecEvidence

open MakotoPkg.Goals

-- Automatic proofs

theorem encode : G1 := by unfold G1; ukehi_auto

theorem decode : G2 := by unfold G2; ukehi_auto

theorem wordRoundTrip : G3 := by unfold G3; ukehi_auto

theorem caller : G5 := by unfold G5; ukehi_auto

theorem encodePositive : G6 := by unfold G6; ukehi_auto

theorem encodeNegative : G7 := by unfold G7; ukehi_auto

theorem decodePositive : G8 := by unfold G8; ukehi_auto

theorem decodeNegative : G9 := by unfold G9; ukehi_auto

-- Explicit proofs

theorem bytesRoundTrip : G4 := by
  unfold G4
  intro bytes ⟨hlen, hwf⟩
  have h0 := hwf 0 (by decide) (by decide)
  have h1 := hwf 1 (by decide) (by decide)
  calc
    _ = [Makoto.Seq.get bytes 0, Makoto.Seq.get bytes 1] := by
      unfold MakotoPkg.m_codec.sf_encode_spec MakotoPkg.m_codec.sf_decode_spec
      rw [Makoto.Word.bor_u16_bytes _ _ h0.1 h0.2 h1.1 h1.2, Makoto.Word.band_u16_low_byte]
      simp only [List.cons.injEq, and_true]
      omega
    _ = bytes := by
      rw [Makoto.Seq.get_eq_getElem bytes (by decide : (0 : Int) ≤ 0) (by omega),
          Makoto.Seq.get_eq_getElem bytes (by decide : (0 : Int) ≤ 1) (by omega)]
      exact (List.eq_getElem_of_length_eq_two bytes (by unfold Makoto.Seq.len at hlen; omega)).symm

-- Rejected mutation

theorem rejectSwappedBytes : ¬ G10 := by
  fail_if_success have : G10 := by unfold G10; ukehi_auto
  intro claimed
  have wrong : (258 : Int) = MakotoPkg.m_codec.sf_decode_spec [1, 2] := by
    apply claimed [1, 2] 0 1 1 256 1 2 2 258
    all_goals try decide
    constructor
    · decide
    · intro i hlo hhi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
  exact (by decide : (258 : Int) ≠ MakotoPkg.m_codec.sf_decode_spec [1, 2]) wrong

end CodecEvidence
