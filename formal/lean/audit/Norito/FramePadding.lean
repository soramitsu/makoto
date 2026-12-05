import Lean

/-! The four AArch64 words for LDRB/post-index, CBNZ, SUBS and B.NE have a
single backedge. The caller checks both branch encodings against the linked
function, supplies a positive count, and proves the accessed range valid. -/
namespace Norito.FramePadding

def loop (load : Nat → UInt8) (p : Nat) : Nat → Bool
  | 0 => true
  | n+1 => if load p != 0 then false else loop load (p+1) n

theorem checked (load : Nat → UInt8) (p n : Nat) :
    loop load p n = true ↔ ∀ i, i < n → load (p+i) = 0 := by
  induction n generalizing p with
  | zero => simp [loop]
  | succ n ih =>
    rw [loop]
    by_cases h : load p = 0
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, if_false, ih]
      constructor
      · intro tail i bound
        cases i with
        | zero => simpa using h
        | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using tail j (by omega)
      · intro all i bound
        simpa [Nat.add_assoc, Nat.add_comm 1] using all (i+1) (by omega)
    · simp only [bne_iff_ne.mpr h, if_true, Bool.false_eq_true, false_iff]
      intro all
      exact h (by simpa using all 0 (by omega))

/-- A valid nonwrapping incoming buffer range makes every postincrement and
the final one-past address exact and every loaded byte belong to that range. -/
theorem addresses (base p n len : Nat) (valid : base + len < 2^64) (within : p+n ≤ len)
    (i : Nat) (active : i < n) :
    p+i < len ∧ base+(p+i)+1 < 2^64 ∧ n-i-1 < n-i := by omega

/-- Literal tag comparison loads one byte at each independent pointer and
rejects immediately on inequality. The verifier checks both increments, the
unsigned countdown and the two linked branch targets. -/
def tagLoop (a b : Nat → UInt8) (p q : Nat) : Nat → Bool
  | 0 => true
  | n+1 => if a p != b q then false else tagLoop a b (p+1) (q+1) n

theorem tag_checked (a b : Nat → UInt8) (p q n : Nat) :
    tagLoop a b p q n = true ↔ ∀ i, i < n → a (p+i) = b (q+i) := by
  induction n generalizing p q with
  | zero => simp [tagLoop]
  | succ n ih =>
    rw [tagLoop]
    by_cases h : a p = b q
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, if_false, ih]
      constructor
      · intro tail i bound
        cases i with
        | zero => simpa using h
        | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using tail j (by omega)
      · intro all i bound
        simpa [Nat.add_assoc, Nat.add_comm 1] using all (i+1) (by omega)
    · simp only [bne_iff_ne.mpr h, if_true, Bool.false_eq_true, false_iff]
      intro all
      exact h (by simpa using all 0 (by omega))

open Lean in
run_cmd do
  for name in [``checked,``addresses,``tag_checked] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unapproved assumption {ax}"

end Norito.FramePadding
