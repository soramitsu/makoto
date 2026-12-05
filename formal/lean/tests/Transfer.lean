import Makoto.Proof.Auto

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = true) →
    False ↔ ((x0_amount ≤ x0_from) ∧ ((x0_to + x0_amount) ≤ (18446744073709551615 : Int)))

def G2 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_to)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (t1_0 < x0_amount))) →
    (h9 : t2_0 = true) →
    (¬ False) → ((x0_from = x0_from) ∧ (x0_to = x0_to))

def G3 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_to)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (t1_0 < x0_amount))) →
    (h9 : t2_0 = true) →
    False ↔ ((x0_amount ≤ x0_from) ∧ ((x0_to + x0_amount) ≤ (18446744073709551615 : Int)))

def G4 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_to)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (t1_0 < x0_amount))) →
    (h9 : t2_0 = false) →
    ((0 : Int) ≤ (x0_from - x0_amount)) ∧ ((x0_from - x0_amount) ≤ (18446744073709551615 : Int))

def G5 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool) (t3_0 : Int) (x1_from : Int),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_to)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (t1_0 < x0_amount))) →
    (h9 : t2_0 = false) →
    (h10 : t3_0 = (x0_from - x0_amount)) →
    (h11 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h12 : x1_from = t3_0) →
    (h13 : ((0 : Int) ≤ x1_from) ∧ (x1_from ≤ (18446744073709551615 : Int))) →
    ((0 : Int) ≤ (x0_to + x0_amount)) ∧ ((x0_to + x0_amount) ≤ (18446744073709551615 : Int))

def G6 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool) (t3_0 : Int) (x1_from : Int) (t4_0 : Int) (x1_to : Int),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_to)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (t1_0 < x0_amount))) →
    (h9 : t2_0 = false) →
    (h10 : t3_0 = (x0_from - x0_amount)) →
    (h11 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h12 : x1_from = t3_0) →
    (h13 : ((0 : Int) ≤ x1_from) ∧ (x1_from ≤ (18446744073709551615 : Int))) →
    (h14 : t4_0 = (x0_to + x0_amount)) →
    (h15 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h16 : x1_to = t4_0) →
    (h17 : ((0 : Int) ≤ x1_to) ∧ (x1_to ≤ (18446744073709551615 : Int))) →
    True ↔ ((x0_amount ≤ x0_from) ∧ ((x0_to + x0_amount) ≤ (18446744073709551615 : Int)))

def G7 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool) (t3_0 : Int) (x1_from : Int) (t4_0 : Int) (x1_to : Int),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_to)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (t1_0 < x0_amount))) →
    (h9 : t2_0 = false) →
    (h10 : t3_0 = (x0_from - x0_amount)) →
    (h11 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h12 : x1_from = t3_0) →
    (h13 : ((0 : Int) ≤ x1_from) ∧ (x1_from ≤ (18446744073709551615 : Int))) →
    (h14 : t4_0 = (x0_to + x0_amount)) →
    (h15 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h16 : x1_to = t4_0) →
    (h17 : ((0 : Int) ≤ x1_to) ∧ (x1_to ≤ (18446744073709551615 : Int))) →
    True → ((x1_from = (x0_from - x0_amount)) ∧ ((x1_to = (x0_to + x0_amount)) ∧ ((x1_from + x1_to) = (x0_from + x0_to))))

def G8 : Prop :=
  (((0 : Int) ≤ (5 : Int)) ∧ ((5 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (3 : Int)) ∧ ((3 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (2 : Int)) ∧ ((2 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (3 : Int)) ∧ ((3 : Int) ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ (5 : Int)) ∧ ((5 : Int) ≤ (18446744073709551615 : Int))))))

def G9 : Prop :=
  (True ↔ (((2 : Int) ≤ (5 : Int)) ∧ (((3 : Int) + (2 : Int)) ≤ (18446744073709551615 : Int)))) ∧ ((True → (((3 : Int) = ((5 : Int) - (2 : Int))) ∧ (((5 : Int) = ((3 : Int) + (2 : Int))) ∧ (((3 : Int) + (5 : Int)) = ((5 : Int) + (3 : Int)))))) ∧ ((¬ True) → (((3 : Int) = (5 : Int)) ∧ ((5 : Int) = (3 : Int)))))

def G10 : Prop :=
  (((0 : Int) ≤ (5 : Int)) ∧ ((5 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (3 : Int)) ∧ ((3 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (2 : Int)) ∧ ((2 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (5 : Int)) ∧ ((5 : Int) ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ (3 : Int)) ∧ ((3 : Int) ≤ (18446744073709551615 : Int))))))

def G11 : Prop :=
  ¬ ((False ↔ (((2 : Int) ≤ (5 : Int)) ∧ (((3 : Int) + (2 : Int)) ≤ (18446744073709551615 : Int)))) ∧ ((False → (((5 : Int) = ((5 : Int) - (2 : Int))) ∧ (((3 : Int) = ((3 : Int) + (2 : Int))) ∧ (((5 : Int) + (3 : Int)) = ((5 : Int) + (3 : Int)))))) ∧ ((¬ False) → (((5 : Int) = (5 : Int)) ∧ ((3 : Int) = (3 : Int))))))

def G12 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (cr0 : Bool) (cw0_0 : Int) (cw0_1 : Int) (x1_from : Int) (x1_to : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : ((0 : Int) ≤ cw0_0) ∧ (cw0_0 ≤ (18446744073709551615 : Int))) →
    (h5 : ((0 : Int) ≤ cw0_1) ∧ (cw0_1 ≤ (18446744073709551615 : Int))) →
    (h6 : (cr0 = true) ↔ ((x0_amount ≤ x0_from) ∧ ((x0_to + x0_amount) ≤ (18446744073709551615 : Int)))) →
    (h7 : (cr0 = true) → ((cw0_0 = (x0_from - x0_amount)) ∧ ((cw0_1 = (x0_to + x0_amount)) ∧ ((cw0_0 + cw0_1) = (x0_from + x0_to))))) →
    (h8 : (¬ (cr0 = true)) → ((cw0_0 = x0_from) ∧ (cw0_1 = x0_to))) →
    (h9 : x1_from = cw0_0) →
    (h10 : x1_to = cw0_1) →
    (h11 : t0_0 = cr0) →
    (t0_0 = true) → ((x1_from + x1_to) = (x0_from + x0_to))

def G13 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (x1_from : Int) (t2_0 : Int) (t3_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = (x0_from - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : x1_from = t1_0) →
    (h9 : ((0 : Int) ≤ x1_from) ∧ (x1_from ≤ (18446744073709551615 : Int))) →
    (h10 : t2_0 = ((18446744073709551615 : Int) - x0_to)) →
    (h11 : ((0 : Int) ≤ t2_0) ∧ (t2_0 ≤ (18446744073709551615 : Int))) →
    (h12 : t3_0 = (decide (t2_0 < x0_amount))) →
    (h13 : t3_0 = true) →
    (¬ False) → ((x1_from = x0_from) ∧ (x0_to = x0_to))

end MakotoPkg.Goals

open MakotoPkg.Goals
namespace TransferEvidence

theorem insufficient : G1 := by unfold G1; ukehi_auto
theorem creditFailure : G2 := by unfold G2; ukehi_auto
theorem creditFailureIff : G3 := by unfold G3; ukehi_auto
theorem debitFits : G4 := by unfold G4; ukehi_auto
theorem creditFits : G5 := by unfold G5; ukehi_auto
theorem successIff : G6 := by unfold G6; ukehi_auto
theorem successAndConservation : G7 := by unfold G7; ukehi_auto
theorem successExampleWf : G8 := by unfold G8; ukehi_auto
theorem successExample : G9 := by unfold G9; ukehi_auto
theorem wrongOutcomeWf : G10 := by unfold G10; ukehi_auto
theorem wrongOutcome : G11 := by unfold G11; ukehi_auto
theorem caller : G12 := by unfold G12; ukehi_auto

-- Mutation: debit precedes the failing credit check.
theorem rejectEarlyDebit : ¬ G13 := by
  fail_if_success have : G13 := by unfold G13; ukehi_auto
  intro h
  have bad := h 1 18446744073709551615 1 false 0 0 0 true
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) rfl (by decide)
    rfl (by decide) rfl rfl (by decide)
  exact (by decide : (0 : Int) ≠ 1) bad.1

end TransferEvidence
