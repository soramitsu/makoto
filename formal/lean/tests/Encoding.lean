import Makoto.Proof.Auto

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_flag : Bool) (x0_slot : Int) (x1_slot : Int) (x2_slot : Int) (x3_slot : Int),
    (h1 : ((0 : Int) ≤ x0_slot) ∧ (x0_slot ≤ (255 : Int))) →
    (h2 : (x0_flag = true) ∨ (x0_flag = false)) →
    (h3 : (x0_flag = true) → (x1_slot = (1 : Int))) →
    (h4 : (x0_flag = true) → (((0 : Int) ≤ x1_slot) ∧ (x1_slot ≤ (255 : Int)))) →
    (h5 : (x0_flag = false) → (x2_slot = (2 : Int))) →
    (h6 : (x0_flag = false) → (((0 : Int) ≤ x2_slot) ∧ (x2_slot ≤ (255 : Int)))) →
    (h7 : (x0_flag = true) → (x3_slot = x1_slot)) →
    (h8 : (x0_flag = false) → (x3_slot = x2_slot)) →
    ((x0_flag = true) → (x3_slot = (1 : Int))) ∧ ((¬ (x0_flag = true)) → (x3_slot = (2 : Int)))

def G2 : Prop :=
  ∀ (x0_flag : Bool) (x0_stop : Bool),
    (h1 : (x0_flag = true) ∨ (x0_flag = false)) →
    (h2 : (x0_flag = true) → (x0_stop = false)) →
    ¬ ((x0_flag = true) ∧ (x0_stop = true))

def G3 : Prop :=
  ∀ (x0_rows : List (List Int)) (x0_i : Int) (x0_j : Int),
    (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_rows)) → (∀ w1 : Int, ((0 : Int) ≤ w1) → ((w1 < (Makoto.Seq.len (Makoto.Seq.get x0_rows w0))) → ((0 : Int) ≤ (Makoto.Seq.get (Makoto.Seq.get x0_rows w0) w1)))))) →
    (h2 : (0 : Int) ≤ x0_i) →
    (h3 : (0 : Int) ≤ x0_j) →
    (h4 : x0_i < (Makoto.Seq.len x0_rows)) →
    (h5 : x0_j < (Makoto.Seq.len (Makoto.Seq.get x0_rows x0_i))) →
    (0 : Int) ≤ (Makoto.Seq.get (Makoto.Seq.get x0_rows x0_i) x0_j)

def G4 : Prop :=
  ((0 : Int) - (1 : Int)) = (0 : Int)

def G5 : Prop :=
  ∃ b0_n : Int, ((0 : Int) ≤ b0_n) ∧ (b0_n < (0 : Int))

def G6 : Prop :=
  ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len ([([(0 : Int), (-1 : Int)] : List Int)] : List (List Int)))) → (∀ w1 : Int, ((0 : Int) ≤ w1) → ((w1 < (Makoto.Seq.len (Makoto.Seq.get ([([(0 : Int), (-1 : Int)] : List Int)] : List (List Int)) w0))) → ((0 : Int) ≤ (Makoto.Seq.get (Makoto.Seq.get ([([(0 : Int), (-1 : Int)] : List Int)] : List (List Int)) w0) w1)))))

def G7 : Prop :=
  ∀ b0_n : Int, ((0 : Int) ≤ b0_n) → ((Makoto.toBool ((0 : Int) ≤ b0_n)) = true)

def G8 : Prop :=
  ∀ (x0_v : Option Int) (x0s1_v : Int),
    (h1 : ∀ w0 : Int, (x0_v = (some w0)) → (((0 : Int) ≤ w0) ∧ (w0 ≤ (255 : Int)))) →
    (h2 : (Option.isSome x0_v) = true) →
    (h3 : x0_v = (some x0s1_v)) →
    (h4 : ((0 : Int) ≤ x0s1_v) ∧ (x0s1_v ≤ (255 : Int))) →
    x0_v = (some x0s1_v)

def G9 : Prop :=
  ∀ (x0_x : Int) (t0_0 : Int) (t1_0 : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (65535 : Int))) →
    (h2 : t0_0 = (x0_x / (256 : Int))) →
    (h3 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (65535 : Int))) →
    (h4 : t1_0 = (x0_x % (256 : Int))) →
    (h5 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (65535 : Int))) →
    x0_x = ((t0_0 * (256 : Int)) + t1_0)

def G10 : Prop :=
  ∀ (x0_x : Int) (x0_k : Int) (t0_0 : Int) (t1_0 : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (65535 : Int))) →
    (h2 : ((0 : Int) ≤ x0_k) ∧ (x0_k ≤ (4294967295 : Int))) →
    (h3 : x0_k < (16 : Int)) →
    (h4 : t0_0 = (x0_x / (Makoto.pow2 x0_k))) →
    (h5 : ((0 : Int) ≤ t0_0) ∧ (t0_0 ≤ (65535 : Int))) →
    (h6 : t1_0 = (t0_0 * (Makoto.pow2 x0_k))) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (65535 : Int))) →
    t1_0 = ((x0_x / (Makoto.pow2 x0_k)) * (Makoto.pow2 x0_k))

def G11 : Prop :=
  ∀ (x0_a : List Bool) (cr0 : Bool) (cw0_0 : List Bool) (x1_a : List Bool) (t0_0 : Bool) (cr1 : Bool) (cw1_0 : List Bool) (x2_a : List Bool) (t1_0 : Bool),
    (h1 : ((0 : Int) ≤ (Makoto.Seq.len x0_a)) ∧ ((Makoto.Seq.len x0_a) ≤ (65535 : Int))) →
    (h2 : ((0 : Int) ≤ (Makoto.Seq.len cw0_0)) ∧ ((Makoto.Seq.len cw0_0) ≤ (65535 : Int))) →
    (h3 : (Makoto.Seq.len cw0_0) = (Makoto.Seq.len x0_a)) →
    (h4 : x1_a = cw0_0) →
    (h5 : t0_0 = cr0) →
    (h6 : ((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ ((Makoto.Seq.len cw1_0) ≤ (65535 : Int))) →
    (h7 : (Makoto.Seq.len cw1_0) = (Makoto.Seq.len x1_a)) →
    (h8 : x2_a = cw1_0) →
    (h9 : t1_0 = cr1) →
    (Makoto.Seq.len x2_a) = (Makoto.Seq.len x0_a)

def G12 : Prop :=
  ∀ (x0_x : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (65535 : Int))) →
    (16 : Int) < (16 : Int)

def G13 : Prop :=
  ∀ (x0_x : Int),
    (h1 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (65535 : Int))) →
    ((0 : Int) ≤ (x0_x * (Makoto.pow2 (16 : Int)))) ∧ ((x0_x * (Makoto.pow2 (16 : Int))) ≤ (65535 : Int))

-- The second of two source assertions of true.
def G14 : Prop :=
  (h1 : True) →
  True

-- Definedness of division by self + 1 in a refinement on u8.
def G15 : Prop :=
  ∀ (self0 : Int),
    (h1 : ((0 : Int) ≤ self0) ∧ (self0 ≤ (255 : Int))) →
    (self0 + (1 : Int)) ≠ (0 : Int)

-- An assert forall in a function with no parameters or allocated versions.
def G16 : Prop :=
  ∀ (b0_i : Int),
    (h1 : ((0 : Int) ≤ b0_i) ∧ (b0_i < (4 : Int))) →
    b0_i ≤ (3 : Int)

-- Instantiating a callee's forall |i: int| x == i at the caller's bound i.
def G17 : Prop :=
  ∀ (b0_i : Int),
    ∀ z0 : Int, b0_i = z0

-- Both ghost arms fall through. The payload survives only in guarded facts.
def G18 : Prop :=
  ∀ (x0_o : Option Int) (b0_p : Int),
    (h1 : ∀ w0 : Int, (x0_o = (some w0)) → ((0 : Int) ≤ w0)) →
    (h2 : ((Option.isSome x0_o) = true) ∨ ((Option.isSome x0_o) = false)) →
    (h3 : ((Option.isSome x0_o) = true) → (x0_o = (some b0_p))) →
    (h4 : ((Option.isSome x0_o) = true) → ((0 : Int) ≤ b0_p)) →
    match x0_o with | some b1_n => ((0 : Int) ≤ b1_n) | none => True

end MakotoPkg.Goals

open MakotoPkg.Goals
namespace EncodingEvidence

theorem assignJoin : G1 := by unfold G1; ukehi_auto
theorem nestedReturn : G2 := by unfold G2; ukehi_auto
theorem independentIndices : G3 := by unfold G3; ukehi_auto
theorem typedBool : G7 := by unfold G7; ukehi_auto
theorem payloadShadow : G8 := by unfold G8; ukehi_auto

theorem unsignedDivRem : G9 := by unfold G9; ukehi_auto
theorem variableShifts : G10 := by unfold G10; ukehi_auto
theorem consecutiveCalls : G11 := by unfold G11; ukehi_auto
theorem repeatedAssertion : G14 := by unfold G14; ukehi_auto
theorem refinementSubject : G15 := by unfold G15; ukehi_auto
theorem openedRange : G16 := by unfold G16; ukehi_auto
theorem joinedGhostPayload : G18 := by unfold G18; ukehi_auto

theorem avoidsCapture : ¬ G17 := by
  fail_if_success have : G17 := by unfold G17; ukehi_auto
  intro h
  exact (by decide : (0 : Int) ≠ 1) (h 0 1)

-- These claims stay open. Each proof exhibits why the claim is false.
theorem integerSubtraction : ¬ G4 := by
  fail_if_success have : G4 := by unfold G4; ukehi_auto
  unfold G4
  decide

theorem noNegativeNatural : ¬ G5 := by
  fail_if_success have : G5 := by unfold G5; ukehi_auto
  rintro ⟨n, lower, upper⟩
  omega

theorem offDiagonal : ¬ G6 := by
  fail_if_success have : G6 := by unfold G6; ukehi_auto
  intro h
  exact (by decide : ¬ ((0 : Int) ≤ -1)) (h 0 (by decide) (by decide) 1 (by decide) (by decide))

-- A u16 left shift by 16 owes the shift and fit checks in that order.
theorem outOfRangeShift : ¬ G12 := by
  fail_if_success have : G12 := by unfold G12; ukehi_auto
  intro h
  exact (by decide : ¬ ((16 : Int) < 16)) (h 1 (by decide))

theorem unfoldedCoefficient : ¬ G13 := by
  fail_if_success have : G13 := by unfold G13; ukehi_auto
  intro h
  exact (by decide : ¬ ((1 : Int) * Makoto.pow2 16 ≤ 65535)) (h 1 (by decide)).2

end EncodingEvidence
