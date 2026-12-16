import audit.NativeProof.GuardedSplice

/-! Two adjacent slice write-backs covering the original list, including
an empty list or an empty half. The equations use the original endpoints. -/

namespace NativeProof.GuardedSplice
open Makoto.Seq

variable {α : Type}

/-- The A1 §11.2 interpretation of `Makoto.V2.list_slice`. The subtraction
precedes conversion to Nat, unlike the subtraction in `Seq.subrange`. -/
def list_slice (src : List α) (a b : Int) : List α :=
  (src.drop a.toNat).take (b - a).toNat

theorem subrange_slice (src : List α) (a b : Int) (ha : 0 ≤ a) :
    subrange src a b = list_slice src a b := by
  unfold subrange list_slice
  rw [show b.toNat - a.toNat = (b - a).toNat by omega]

/-- The lengths, widths, endpoint equalities and write-back equation are
premises from the original context. Reads range over all integer indices,
including negative and past-end indices. -/
theorem contiguous [Inhabited α] (src dst left right : List α) (a b c d : Int)
    (guard : a = 0 ∧ a ≤ b ∧ b = c ∧ c ≤ d ∧ d = len src ∧
      len left = b - a ∧ len right = d - c)
    (write : dst = splice (splice src a b left) c d right) :
    dst = concat left right ∧ len dst = len src ∧
    subrange dst 0 b = left ∧ subrange dst c (len dst) = right ∧
    subrange src 0 b = list_slice src a b ∧
    subrange src c (len src) = list_slice src c d ∧
    ∀ i : Int, get dst i = get (concat left right) i := by
  obtain ⟨start, lo, join, hi, stop, first, second⟩ := guard
  have split : c.toNat = left.length := by unfold len at first; omega
  have mid : splice src a b left = left ++ src.drop b.toNat := by simp [splice, start]
  have size : (left ++ src.drop b.toNat).length = d.toNat := by
    rw [List.length_append, List.length_drop]
    unfold len at first stop
    omega
  have assembled : dst = concat left right := by
    rw [write, mid]
    unfold splice concat
    rw [split, List.take_append_length, ← size, List.drop_length, List.append_nil]
  have total : len dst = len src := by rw [assembled, len_concat]; omega
  refine ⟨assembled, total, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [assembled, subrange, concat, join, split, Int.toNat_zero,
      List.drop_zero, Nat.sub_zero, List.take_append_length]
  · rw [total]
    have width : (len src).toNat - c.toNat = right.length := by unfold len at *; omega
    unfold subrange
    rw [width, assembled, concat, split, List.drop_append_length, List.take_length]
  · rw [start, subrange_slice _ _ _ (by decide)]
  · rw [stop, subrange_slice _ _ _ (by omega)]
  · intro i
    rw [assembled]

/-- Without a shared endpoint, a gap preserves an original cell and
an overlap can overwrite part of the first write. -/
theorem noncontiguous :
    splice (splice [1, 2, 3] 0 1 [4]) 2 3 [5] ≠ concat [4] [5] ∧
    splice (splice [1, 2, 3] 0 2 [4, 5]) 1 3 [6, 7] ≠ concat [4, 5] [6, 7] := by
  decide

/-- A missing prefix or suffix survives both writes. -/
theorem incomplete :
    splice (splice [1, 2, 3] 1 2 [4]) 2 3 [5] ≠ concat [4] [5] ∧
    splice (splice [1, 2, 3] 0 1 [4]) 1 2 [5] ≠ concat [4] [5] := by
  decide

/-- A short first write moves the split. A short second write changes
the total length even when the concatenation equation still holds. -/
theorem changed_width :
    splice (splice [1, 2] 0 1 []) 1 2 [3] ≠ concat [] [3] ∧
    len (splice (splice [1, 2] 0 1 [3]) 1 2 []) ≠ len [1, 2] := by
  decide

theorem negative_start : subrange [1] (-1) 0 ≠ list_slice [1] (-1) 0 := by decide

end NativeProof.GuardedSplice
