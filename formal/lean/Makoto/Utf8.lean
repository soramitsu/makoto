import Std.Tactic

/-! The scalar decoder counts the suffix bytes of each code point. The native
    vector check looks back three bytes in each lane. The two definitions
    accept the same byte lists, for every partition into vector blocks. -/
namespace Makoto.Utf8

structure History where
  one : Nat
  two : Nat
  three : Nat

def History.push (h : History) (b : Nat) : History := ⟨b, h.one, h.two⟩

def tailCount (b : Nat) : Nat :=
  if 0xf0 ≤ b then 3 else if 0xe0 ≤ b then 2 else if 0xc0 ≤ b then 1 else 0

def lower (p : Nat) : Nat := if p = 0xe0 then 0xa0 else if p = 0xf0 then 0x90 else 0x80
def upper (p : Nat) : Nat := if p = 0xed then 0xa0 else if p = 0xf4 then 0x90 else 0xc0

/-- A scalar begins with ASCII or a legal lead (C2 through F4). Its first
    continuation narrows the range for E0, ED, F0 and F4, excluding overlong
    encodings, surrogate code points and values beyond U+10FFFF. -/
def scalar (remaining lo hi : Nat) : List Nat → Prop
  | [] => remaining = 0
  | b :: bs =>
    if remaining = 0 then
      (b < 0x80 ∨ 0xc2 ≤ b ∧ b ≤ 0xf4) ∧ scalar (tailCount b) (lower b) (upper b) bs
    else lo ≤ b ∧ b < hi ∧ scalar (remaining - 1) 0x80 0xc0 bs

def needed (h : History) : Prop := 0xc0 ≤ h.one ∨ 0xe0 ≤ h.two ∨ 0xf0 ≤ h.three

def restricted (p b : Nat) : Prop :=
  (p = 0xe0 → 0xa0 ≤ b) ∧ (p = 0xed → b < 0xa0) ∧
  (p = 0xf0 → 0x90 ≤ b) ∧ (p = 0xf4 → b < 0x90)

/-- The local rule applied independently to each SIMD lane. -/
def lane (h : History) (b : Nat) : Prop :=
  (b < 0xc0 ∨ 0xc2 ≤ b) ∧ b ≤ 0xf4 ∧
  ((0x80 ≤ b ∧ b < 0xc0) ↔ needed h) ∧ restricted h.one b

def pending (h : History) : Nat :=
  max (tailCount h.one) (max (tailCount h.two - 1) (tailCount h.three - 2))

private theorem thresholds (b : Nat) :
    (0 < tailCount b ↔ 0xc0 ≤ b) ∧ (1 < tailCount b ↔ 0xe0 ≤ b) ∧
    (2 < tailCount b ↔ 0xf0 ≤ b) ∧ tailCount b ≤ 3 := by
  unfold tailCount
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem needs_pending (h : History) : needed h ↔ 0 < pending h := by
  have := thresholds h.one
  have := thresholds h.two
  have := thresholds h.three
  unfold needed pending
  omega

private theorem pending_push (h : History) (b : Nat) :
    pending (h.push b) = max (tailCount b) (pending h - 1) := by
  have := (thresholds h.three).2.2.2
  simp only [pending, History.push]
  omega

private theorem second_range (p b : Nat) :
    (0x80 ≤ b ∧ b < 0xc0 ∧ restricted p b) ↔ lower p ≤ b ∧ b < upper p := by
  unfold restricted lower upper
  split <;> split <;> (repeat' split) <;> omega

private theorem idle (h : History) (b : Nat) (hz : pending h = 0) :
    lane h b ↔ (b < 0x80 ∨ 0xc2 ≤ b ∧ b ≤ 0xf4) := by
  have hn : ¬ needed h := by rw [needs_pending, hz]; decide
  have hp : h.one < 0xc0 := by unfold needed at hn; omega
  simp only [lane, hn, iff_false, restricted]
  omega

private theorem active (h : History) (b : Nat) (hn : pending h ≠ 0) :
    lane h b ↔ lower h.one ≤ b ∧ b < upper h.one := by
  have hw : needed h := (needs_pending h).mpr (by omega)
  rw [← second_range]
  simp only [lane, hw, iff_true]
  constructor
  · rintro ⟨_, _, ⟨lo, hi⟩, hr⟩; exact ⟨lo, hi, hr⟩
  · rintro ⟨lo, hi, hr⟩; exact ⟨Or.inl hi, by omega, ⟨lo, hi⟩, hr⟩

private theorem default_bounds (b : Nat) (hb : b < 0xc0) :
    tailCount b = 0 ∧ lower b = 0x80 ∧ upper b = 0xc0 := by
  have hf : ¬ 0xf0 ≤ b := by omega
  have he : ¬ 0xe0 ≤ b := by omega
  have hc : ¬ 0xc0 ≤ b := by omega
  have h0 : b ≠ 0xe0 := by omega
  have hd : b ≠ 0xed := by omega
  have h1 : b ≠ 0xf0 := by omega
  have h4 : b ≠ 0xf4 := by omega
  simp only [tailCount, lower, upper, if_neg hf, if_neg he, if_neg hc, if_neg h0,
    if_neg hd, if_neg h1, if_neg h4, and_self]

/-- A zero lane at the end rejects every unfinished sequence. -/
theorem sentinel (h : History) : lane h 0 ↔ pending h = 0 := by
  by_cases hz : pending h = 0
  · rw [idle h 0 hz]; omega
  · have hw := (needs_pending h).mpr (Nat.pos_of_ne_zero hz)
    simp [lane, hw, hz]

def vector (h : History) : List Nat → Prop
  | [] => lane h 0
  | b :: bs => lane h b ∧ vector (h.push b) bs

theorem vector_equivalent (h : History) (bytes : List Nat) :
    vector h bytes ↔ scalar (pending h) (lower h.one) (upper h.one) bytes := by
  induction bytes generalizing h with
  | nil => exact sentinel h
  | cons b bs ih =>
    simp only [vector, scalar, ih, pending_push]
    simp only [History.push]
    by_cases hz : pending h = 0
    · simp [idle h b hz, hz]
    · simp only [active h b hz, hz, if_false]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, rest⟩
        have hr := (second_range h.one b).mpr ⟨hlo, hhi⟩
        obtain ⟨ht, hl, hu⟩ := default_bounds b hr.2.1
        exact ⟨hlo, hhi, by simpa [ht, hl, hu] using rest⟩
      · rintro ⟨hlo, hhi, rest⟩
        have hr := (second_range h.one b).mpr ⟨hlo, hhi⟩
        obtain ⟨ht, hl, hu⟩ := default_bounds b hr.2.1
        exact ⟨⟨hlo, hhi⟩, by simpa [ht, hl, hu] using rest⟩

def lanes (h : History) : List Nat → Prop
  | [] => True
  | b :: bs => lane h b ∧ lanes (h.push b) bs

def blocks (h : History) : List (List Nat) → Prop
  | [] => lane h 0
  | block :: more => lanes h block ∧ blocks (block.foldl History.push h) more

private theorem vector_append (h : History) (xs ys : List Nat) :
    vector h (xs ++ ys) ↔ lanes h xs ∧ vector (xs.foldl History.push h) ys := by
  induction xs generalizing h with
  | nil => simp [lanes]
  | cons b bs ih => simp only [List.cons_append, List.foldl_cons, vector, lanes, ih, and_assoc]

/-- At every block boundary the final three bytes suffice as history.
    Blocks may be empty and leads and continuations may occupy different blocks. -/
theorem blocks_equivalent (h : History) (chunks : List (List Nat)) :
    blocks h chunks ↔ vector h chunks.flatten := by
  induction chunks generalizing h with
  | nil => rfl
  | cons chunk more ih => simp only [List.flatten_cons, vector_append, blocks, ih]

theorem validates_utf8 (chunks : List (List Nat)) :
    blocks ⟨0, 0, 0⟩ chunks ↔ scalar 0 0x80 0xc0 chunks.flatten := by
  rw [blocks_equivalent, vector_equivalent]
  rfl

/-- Skipping a prefix of ASCII bytes preserves the scalar start state. -/
theorem ascii_prefix (xs ys : List Nat) (ha : ∀ b ∈ xs, b < 0x80) :
    scalar 0 0x80 0xc0 (xs ++ ys) ↔ scalar 0 0x80 0xc0 ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := ha x List.mem_cons_self
    have hs : ∀ b ∈ xs, b < 0x80 := fun b h => ha b (List.mem_cons_of_mem x h)
    obtain ⟨ht, hl, hu⟩ := default_bounds x (by omega)
    simpa [scalar, hx, ht, hl, hu] using ih hs

private theorem zeros (h : History) (n : Nat) :
    vector h (List.replicate n 0) ↔ lane h 0 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, vector, ih, sentinel, pending_push]
    have ht : tailCount 0 = 0 := rfl
    rw [ht, Nat.zero_max]
    omega

/-- The SIMD tail can fill every unused lane with ASCII zero. -/
theorem padded_end (h : History) (xs : List Nat) (n : Nat) :
    vector h (xs ++ List.replicate n 0) ↔ vector h xs := by
  rw [vector_append, zeros]
  have he := vector_append h xs []
  simpa [vector] using he.symm

set_option maxRecDepth 8192 in
/-- Exact C byte masks for a continuation and forbidden C0/C1 leaders. -/
theorem native_byte_masks : ∀ x : Fin 256,
    ((x.val &&& 0xc0) = 0x80 ↔ 0x80 ≤ x.val ∧ x.val < 0xc0) ∧
    ((x.val &&& 0xfe) = 0xc0 ↔ 0xc0 ≤ x.val ∧ x.val < 0xc2) := by decide

end Makoto.Utf8
