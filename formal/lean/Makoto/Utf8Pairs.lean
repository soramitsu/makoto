import Makoto.Utf8
import Makoto.Utf8Lookup

/-! The Arm byte-pair validator checks each lead on arrival of the next byte.
    Its zero sentinel therefore discharges both the final lead check and the
    scalar decoder's outstanding continuation count. -/
namespace Makoto.Utf8.Lookup

private def far (h : History) : Prop := 0xe0 ≤ h.two ∨ 0xf0 ≤ h.three
private instance (h : History) : Decidable (far h) := inferInstanceAs (Decidable (_ ∨ _))

private def coherent (h : History) : Prop := far h → cont h.one
private def legal (b : Nat) : Prop := (b < 0xc0 ∨ 0xc2 ≤ b) ∧ b ≤ 0xf4
private def shape (h : History) (b : Nat) : Prop := (cont b ↔ needed h) ∧ restricted h.one b

def acceptsPair (h : History) (b : Nat) : Prop :=
  flags h.one b = (if far h then 128 else 0)

private instance (b : Nat) : Decidable (legal b) := inferInstanceAs (Decidable ((_ ∨ _) ∧ _))

private theorem highBit (low : Nat) (hi expected : Prop) [Decidable hi] [Decidable expected]
    (hl : low < 128) :
    low + (if hi then 128 else 0) = (if expected then 128 else 0) ↔
    low = 0 ∧ (hi ↔ expected) := by
  by_cases hh : hi <;> by_cases hx : expected <;> simp [hh, hx] <;> omega

private theorem flagBound (q : Prop) [Decidable q] (n : Nat) :
    (if q then n else 0) ≤ n := by split <;> omega

private theorem pairStep (h : History) (b : Nat) (hp : h.one < 256) (hb : b < 256)
    (hist : coherent h) : acceptsPair h b ↔ legal h.one ∧ shape h b := by
  simp only [acceptsPair, flags_eq h.one b hp hb, specFlags]
  rw [highBit]
  · simp only [Nat.add_eq_zero_iff, ite_eq_right_iff, Nat.reduceEqDiff, imp_false,
      legal, shape, restricted, needed, far, cont]
    unfold coherent far cont at hist
    omega
  · have := flagBound (0xc0 ≤ h.one ∧ ¬cont b) 1
    have := flagBound (h.one < 0x80 ∧ cont b) 2
    have := flagBound (h.one = 0xe0 ∧ 0x80 ≤ b ∧ b < 0xa0) 4
    have := flagBound (h.one = 0xed ∧ 0xa0 ≤ b ∧ b < 0xc0) 8
    have := flagBound ((h.one = 0xc0 ∨ h.one = 0xc1) ∧ cont b) 16
    have := flagBound ((h.one = 0xf0 ∨ 0xf5 ≤ h.one) ∧ 0x80 ≤ b ∧ b < 0x90) 32
    have := flagBound (0xf4 ≤ h.one ∧ 0x90 ≤ b ∧ b < 0xc0) 64
    omega

private theorem coherent_push (h : History) (b : Nat) (hs : shape h b) : coherent (h.push b) := by
  intro hf
  apply hs.1.mpr
  change 0xe0 ≤ h.one ∨ 0xf0 ≤ h.two at hf
  unfold needed
  omega

private theorem laneShape (h : History) (b : Nat) : lane h b ↔ legal b ∧ shape h b := by
  simp only [lane, legal, shape, cont, and_assoc]

def pairScan (h : History) : List (Fin 256) → Prop
  | [] => acceptsPair h 0
  | b :: bs => acceptsPair h b.val ∧ pairScan (h.push b.val) bs

/-- Lookup tables check the previous lead; an accepted prefix rules out
    overlaps between a new lead and an older outstanding continuation. -/
theorem pairs_equivalent (h : History) (bytes : List (Fin 256)) (hp : h.one < 256)
    (hist : coherent h) :
    pairScan h bytes ↔ legal h.one ∧ vector h (bytes.map Fin.val) := by
  induction bytes generalizing h with
  | nil =>
    rw [pairScan, pairStep h 0 hp (by decide) hist]
    simp only [List.map_nil, vector, laneShape]
    have hz : legal 0 := by decide
    simp [hz]
  | cons b bs ih =>
    rw [pairScan, pairStep h b.val hp b.isLt hist]
    simp only [List.map_cons, vector, laneShape]
    constructor
    · rintro ⟨⟨hpLegal, hs⟩, rest⟩
      obtain ⟨hbLegal, rest⟩ := (ih (h.push b.val) b.isLt (coherent_push h b.val hs)).mp rest
      exact ⟨hpLegal, ⟨hbLegal, hs⟩, rest⟩
    · rintro ⟨hpLegal, ⟨hbLegal, hs⟩, rest⟩
      exact ⟨⟨hpLegal, hs⟩, (ih (h.push b.val) b.isLt (coherent_push h b.val hs)).mpr
        ⟨hbLegal, rest⟩⟩

/-- The Arm lookup path agrees with the scalar decoder over every byte string. -/
theorem lookup_validates_utf8 (bytes : List (Fin 256)) :
    pairScan ⟨0,0,0⟩ bytes ↔ scalar 0 0x80 0xc0 (bytes.map Fin.val) := by
  rw [pairs_equivalent _ bytes (by decide) (by intro h; simp [far] at h), vector_equivalent]
  have hz : legal 0 := by decide
  exact and_iff_right hz

end Makoto.Utf8.Lookup
