import TextCopy

/-! The caller's native effects after routing the actual validated calls to
their callee proofs. Write the length as an eight-byte little-endian usize;
the fixed array occupies the first 65,535 bytes and is followed by padding. -/
namespace Norito.Native.TextObject
open Makoto.NativeLoops.Suffix
open Norito.Native.TextCopy

abbrev Memory := Nat → UInt8

def storeLen (m : Memory) (atByte n : Nat) : Memory := fun i =>
  if atByte ≤ i ∧ i < atByte + 8 then UInt8.ofNat (n / 256^(i-atByte)) else m i

def sourceAssign (m : Memory) (s d n : Nat) (valid : Bool) : Bool × Memory :=
  if 65535 < n ∨ valid = false then (false, m) else
    (true, storeLen (copy m s d n) (d+65536) n)

def nativeAssign (shift used : Nat) (m : Memory) (s d n : Nat) (valid : Bool) : Bool × Memory :=
  if n / 2^shift ≠ 0 then (false, m) else if valid = false then (false, m) else
    (true, storeLen (move m s d n) (d+used) n)

/-- CSEL HI chooses the non-wrapping unsigned address difference in the
release copy dispatch. With disjoint loans its B.HS selects memcpy. -/
theorem release_copy_route (s d n : Nat) (nonempty : 0 < n)
    (source : s < 2^64) (dest : d < 2^64) (separate : s+n ≤ d ∨ d+n ≤ s) :
    s ≠ d ∧ n ≤ (if s < d then (d + 2^64 - s) % 2^64 else (s + 2^64 - d) % 2^64) := by
  constructor
  · omega
  · split <;> omega

theorem release_empty_copy (m : Memory) (s d : Nat) : move m s d 0 = m := by
  funext i
  simp [move]
  omega

theorem assignment (m : Memory) (s d n : Nat) (valid : Bool)
    (separate : s+n ≤ d ∨ d+n ≤ s) :
    nativeAssign 16 65536 m s d n valid = sourceAssign m s d n valid := by
  unfold nativeAssign sourceAssign
  rw [scalar_eq_memcpy _ _ _ _ separate]
  change (if n / 65536 ≠ 0 then _ else _) = _
  by_cases h : 65535 < n
  · rw [if_pos (by omega), if_pos (Or.inl h)]
  · have div : n / 65536 = 0 := by omega
    simp [div, h]

/-- Check every observed zero-store interval in the private initializer
is adjacent to the preceding one and that they cover the exact byte count. -/
def covering (fromByte : Nat) : List (Nat × Nat) → Option Nat
  | [] => some fromByte
  | (offset, width) :: rest =>
    if fromByte = offset then covering (fromByte+width) rest else none

def zeroRange (m : Memory) (start count : Nat) : Memory := fun i =>
  if start ≤ i ∧ i < start+count then 0 else m i

def stores (m : Memory) (base : Nat) : List (Nat × Nat) → Memory
  | [] => m
  | (offset, width)::rest => stores (zeroRange m (base+offset) width) base rest

private theorem joinZeros (m : Memory) (start a b : Nat) :
    zeroRange (zeroRange m start a) (start+a) b = zeroRange m start (a+b) := by
  funext i
  by_cases first : start ≤ i ∧ i < start+a
  · have later : ¬(start+a ≤ i ∧ i < start+a+b) := by omega
    have full : start ≤ i ∧ i < start+(a+b) := by omega
    simp [zeroRange, first, later, full]
  · by_cases later : start+a ≤ i ∧ i < start+a+b
    · have full : start ≤ i ∧ i < start+(a+b) := by omega
      simp [zeroRange, later, full]
    · have full : ¬(start ≤ i ∧ i < start+(a+b)) := by omega
      simp [zeroRange, first, later, full]

theorem stores_cover (m : Memory) (base start finish : Nat) (rs : List (Nat × Nat))
    (h : covering start rs = some finish) :
    stores m base rs = zeroRange m (base+start) (finish-start) := by
  induction rs generalizing m start with
  | nil =>
    simp only [covering, Option.some.injEq] at h
    subst finish; funext i; simp [stores,zeroRange]; omega
  | cons row rest ih =>
    obtain ⟨off,width⟩ := row
    simp only [covering] at h
    split at h <;> rename_i hh
    · subst off
      have bound : ∀ (s f : Nat) (xs : List (Nat × Nat)), covering s xs = some f → s ≤ f := by
        intro s f xs
        induction xs generalizing s with
        | nil => simp [covering]; omega
        | cons pair tail rec =>
          obtain ⟨o,w⟩ := pair
          simp only [covering]; split
          · intro eq; exact Nat.le_trans (Nat.le_add_right _ _) (rec _ eq)
          · simp
      have b := bound _ _ _ h
      rw [stores, ih _ _ h]
      rw [show base + (start+width) = (base+start)+width by omega, joinZeros]
      rw [show width + (finish-(start+width)) = finish-start by omega]
    · contradiction

/-- Copying the fully initialized array and clearing the padding and used
field produces precisely the all-zero object; other caller memory is preserved. -/
theorem constructor (m : Memory) (s d : Nat) :
    zeroRange (move (zeroRange m s 65535) s d 65535) (d+65535) 9 =
      zeroRange (zeroRange m s 65535) d 65544 := by
  funext i
  simp only [zeroRange, move]
  split <;> split <;> try rfl
  all_goals repeat' first | split | rfl | omega

end Norito.Native.TextObject
