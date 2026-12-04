import Makoto.Utf8Pairs

/-! The signed Core scans eight-byte words with a zero-padded last word.
The linked ARM64 scans sixteen-byte vectors with a zero-padded last vector.
Both consume a complete final zero block on an exact-length boundary.
These lemmas connect both physical padding conventions to the scalar UTF-8
language over arbitrarily partitioned byte lists. -/
namespace Norito.Utf8Machine
open Makoto.Utf8
open Makoto.Utf8.Lookup

abbrev Byte := Fin 256
abbrev Test := History → Nat → Prop

def steps (test : Test) (h : History) : List Byte → Prop
  | [] => True
  | b :: bs => test h b ∧ steps test (h.push b) bs

def withSentinel (test : Test) (h : History) : List Byte → Prop
  | [] => test h 0
  | b :: bs => test h b ∧ withSentinel test (h.push b) bs

theorem steps_append (test : Test) (h : History) (a b : List Byte) :
    steps test h (a ++ b) ↔ steps test h a ∧ steps test (a.foldl (fun s (x : Byte) => s.push x.val) h) b := by
  induction a generalizing h with
  | nil => simp [steps]
  | cons x xs ih => simp [steps, ih, and_assoc]

private theorem zero_lane (h : History) :
    lane h 0 ↔ h.one < 192 ∧ h.two < 224 ∧ h.three < 240 := by
  simp [lane, needed, restricted]; omega

private theorem zero_pair (h : History) (hp : h.one < 256) :
    acceptsPair h 0 ↔ h.one < 192 ∧ h.two < 224 ∧ h.three < 240 := by
  change flags h.one 0 = (if h.two ≥ 224 ∨ h.three ≥ 240 then 128 else 0) ↔ _
  rw [flags_eq _ _ hp (by decide)]
  simp [specFlags, cont]
  split <;> split <;> omega

private theorem zeros (test : Test) (stable : ∀ h, h.one < 256 →
    test h 0 → test (h.push 0) 0) (h : History) (bound : h.one < 256) (n : Nat) :
    steps test h (List.replicate (n+1) 0) ↔ test h 0 := by
  induction n generalizing h with
  | zero => simp [steps]
  | succ n ih =>
    rw [List.replicate_succ, steps, ih _ (by change 0 < 256; decide)]
    exact ⟨And.left, fun x => ⟨x,stable _ bound x⟩⟩

theorem padded_sentinel (test : Test) (stable : ∀ h, h.one < 256 →
    test h 0 → test (h.push 0) 0) (h : History) (bound : h.one < 256) (xs : List Byte) (n : Nat) :
    steps test h (xs ++ List.replicate (n+1) 0) ↔ withSentinel test h xs := by
  induction xs generalizing h with
  | nil => exact zeros test stable h bound n
  | cons b bs ih => simp [steps, withSentinel, ih (h.push b.val) b.isLt]

private theorem vector_end (h : History) (xs : List Byte) :
    withSentinel lane h xs ↔ vector h (xs.map Fin.val) := by
  induction xs generalizing h with
  | nil => rfl
  | cons b bs ih => simp [withSentinel, vector, ih]

private theorem pair_end (h : History) (xs : List Byte) :
    withSentinel acceptsPair h xs ↔ pairScan h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons b bs ih => simp [withSentinel, pairScan, ih]

def initial : History := ⟨0,0,0⟩

theorem padded_core (xs : List Byte) (n : Nat) :
    steps lane initial (xs ++ List.replicate (n+1) 0) ↔ scalar 0 128 192 (xs.map Fin.val) := by
  rw [padded_sentinel _ _ _ (by decide), vector_end, vector_equivalent]
  · rfl
  · intro h _ z
    rw [zero_lane] at z ⊢
    simp [History.push]; omega

theorem padded_native (xs : List Byte) (n : Nat) :
    steps acceptsPair initial (xs ++ List.replicate (n+1) 0) ↔ scalar 0 128 192 (xs.map Fin.val) := by
  rw [padded_sentinel _ _ _ (by decide), pair_end, initial, lookup_validates_utf8]
  · intro h b z
    rw [zero_pair h b] at z
    rw [zero_pair _ (by change 0 < 256; decide)]
    simp [History.push]; omega

theorem ascii_prefix (xs ys : List Nat) (h : ∀ x ∈ xs, x < 128) :
    scalar 0 128 192 (xs ++ ys) ↔ scalar 0 128 192 ys := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht : tailCount b = 0 := by unfold tailCount; split <;> (repeat' split) <;> omega
    have hl : lower b = 128 := by unfold lower; split <;> (repeat' split) <;> omega
    have hu : upper b = 192 := by unfold upper; split <;> (repeat' split) <;> omega
    simp [scalar, hb, ht, hl, hu, ih (fun x hx => h x (by simp [hx]))]

end Norito.Utf8Machine
