import Std

/- The original header_end contract uses the first nonzero result of a
   recursive CRLF CRLF scan. The new contract rules out earlier matches
   with a bounded universal. We compare the two relations for every byte
   sequence, input extent, start offset and proposed result. -/
namespace HeaderEnd

abbrev Wire := Nat → Fin 256

def separator (d : Wire) (i : Nat) : Prop :=
  d i = 13 ∧ d (i + 1) = 10 ∧ d (i + 2) = 13 ∧ d (i + 3) = 10

instance (d : Wire) (i : Nat) : Decidable (separator d i) := by
  unfold separator
  infer_instance

def delimiter (d : Wire) (start : Nat) : Nat → Nat
  | 0 => 0
  | left + 1 =>
    if left + 1 < 4 then 0
    else if separator d start then start + 4
    else delimiter d (start + 1) left

-- When used < 3, saturating used - 3 to zero still gives the empty
-- interval since every candidate index is nonnegative.
def clearPrefix (d : Wire) (start stop : Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → ¬separator d i

theorem empty (d : Wire) (start stop : Nat) (h : stop ≤ start) :
    clearPrefix d start stop := by
  intro i lo hi
  omega

theorem step (d : Wire) (start stop : Nat) (h : start < stop) :
    clearPrefix d start stop ↔ ¬separator d start ∧ clearPrefix d (start + 1) stop := by
  constructor
  · intro all
    exact ⟨all start (by omega) h, fun i lo hi => all i (by omega) hi⟩
  · rintro ⟨head, tail⟩ i lo hi
    by_cases eq : i = start
    · exact eq.symm ▸ head
    · exact tail i (by omega) hi

theorem no_match (d : Wire) (start left : Nat) :
    delimiter d start left = 0 ↔ clearPrefix d start (start + left - 3) := by
  induction left generalizing start with
  | zero => exact iff_of_true rfl (empty _ _ _ (by omega))
  | succ n ih =>
    rw [delimiter]
    by_cases short : n + 1 < 4
    · rw [if_pos short]
      exact iff_of_true rfl (empty _ _ _ (by omega))
    rw [if_neg short, step _ _ _ (by omega)]
    by_cases hit : separator d start
    · simp [hit]
    · rw [if_neg hit, ih, show start + 1 + n = start + (n + 1) by omega]
      simp [hit]

theorem first_match (d : Wire) (start left e : Nat)
    (lo : start + 4 ≤ e) (hi : e ≤ start + left) (hit : separator d (e - 4)) :
    delimiter d start left = e ↔ clearPrefix d start (e - 4) := by
  induction left generalizing start with
  | zero => omega
  | succ n ih =>
    rw [delimiter, if_neg (by omega)]
    by_cases here : start + 4 = e
    · rw [show e - 4 = start by omega] at hit
      rw [if_pos hit]
      exact iff_of_true here (empty _ _ _ (by omega))
    rw [step _ _ _ (by omega)]
    by_cases earlier : separator d start
    · simp [earlier, here]
    · rw [if_neg earlier, ih (start + 1) (by omega) (by omega)]
      simp [earlier]

-- The bounds and four returned bytes are common to the two contracts.
def valid (d : Wire) (len start used : Nat) : Option Nat → Prop
  | none => True
  | some e => start + 4 ≤ e ∧ e ≤ used ∧ used ≤ len ∧ separator d (e - 4)

def previous (d : Wire) (len start used : Nat) (r : Option Nat) : Prop :=
  valid d len start used r ∧ (start ≤ used → used ≤ len →
    match r with
    | none => delimiter d start (used - start) = 0
    | some e => delimiter d start (used - start) = e)

def current (d : Wire) (len start used : Nat) (r : Option Nat) : Prop :=
  valid d len start used r ∧
  (start ≤ used → used ≤ len → clearPrefix d start (used - 3) → r = none) ∧
  (start ≤ used → used ≤ len →
    match r with
    | none => clearPrefix d start (used - 3)
    | some e => e ≤ used ∧ clearPrefix d start (e - 4))

theorem equivalent (d : Wire) (len start used : Nat) (r : Option Nat) :
    previous d len start used r ↔ current d len start used r := by
  cases r with
  | none =>
    simp only [previous, current, valid, true_and, no_match]
    constructor
    · exact fun h => ⟨fun _ _ _ => True.intro, fun lo hi => by
        have clear := h lo hi
        rw [Nat.add_sub_of_le lo] at clear
        exact clear⟩
    · rintro ⟨_, h⟩ lo hi
      rw [Nat.add_sub_of_le lo]
      exact h lo hi
  | some e =>
    simp only [previous, current, valid]
    constructor
    · rintro ⟨⟨lo, hi, bound, hit⟩, old⟩
      refine ⟨⟨lo, hi, bound, hit⟩, ?_, ?_⟩
      · intro _ _ clear
        exact False.elim (clear (e - 4) (by omega) (by omega) hit)
      · exact fun ok cap => ⟨hi, (first_match d start (used - start) e lo (by omega) hit).mp (old ok cap)⟩
    · rintro ⟨⟨lo, hi, bound, hit⟩, _, new⟩
      exact ⟨⟨lo, hi, bound, hit⟩, fun ok cap =>
        (first_match d start (used - start) e lo (by omega) hit).mpr (new ok cap).2⟩

-- The framing digit used to be checked by a separate recursive scan.
-- This equivalence holds for every interval, beyond the old 512-byte guard.
def decimal (d : Wire) (i : Nat) : Prop :=
  48 ≤ (d i).val ∧ (d i).val ≤ 57

def previousDigit (d : Wire) (start : Nat) : Nat → Prop
  | 0 => False
  | left + 1 => decimal d start ∨ previousDigit d (start + 1) left

def framingDigit (d : Wire) (start stop : Nat) : Prop :=
  ¬∀ i, start ≤ i → i < stop → ¬decimal d i

theorem digit_iff (d : Wire) (start left : Nat) :
    previousDigit d start left ↔ framingDigit d start (start + left) := by
  induction left generalizing start with
  | zero =>
    rw [previousDigit, framingDigit]
    exact iff_of_false id (fun h => h (by intro i lo hi; omega))
  | succ n ih =>
    rw [previousDigit, ih]
    unfold framingDigit
    constructor
    · rintro (head | tail) all
      · exact all start (by omega) (by omega) head
      · exact tail (fun i lo hi => all i (by omega) (by omega))
    · intro found
      by_cases head : decimal d start
      · exact Or.inl head
      · right
        intro tail
        apply found
        intro i lo hi
        by_cases eq : i = start
        · exact eq.symm ▸ head
        · exact tail i (by omega) (by omega)

-- In a successful parse the only way to reach the full input extent
-- is for all strictly earlier candidates to fail.
theorem full_header (d : Wire) (len start used e : Nat)
    (accepted : current d len start used (some e)) :
    clearPrefix d start (used - 4) ↔ e = used := by
  obtain ⟨⟨lo, hi, bound, hit⟩, _, first⟩ := accepted
  constructor
  · intro clear
    by_cases eq : e = used
    · exact eq
    · exact False.elim (clear (e - 4) (by omega) (by omega) hit)
  · intro eq
    rw [← eq]
    exact (first (by omega) bound).2

-- A witness in the header also satisfies the old scan over the input,
-- even when arbitrary body bytes follow the terminating empty line.
theorem header_digit (d : Wire) (start stop used : Nat)
    (lo : start ≤ stop) (hi : stop ≤ used) (found : framingDigit d start stop) :
    previousDigit d start (used - start) := by
  rw [digit_iff, Nat.add_sub_of_le (by omega)]
  intro absent
  exact found (fun i low high => absent i low (by omega))

end HeaderEnd
