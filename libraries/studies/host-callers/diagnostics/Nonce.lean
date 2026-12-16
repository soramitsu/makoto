import Std

/- Independent model of the four-byte transaction nonce in optional_nonzero.
   Model an initialized byte slice by a total byte function and a declared
   length. Indices are mathematical naturals. The unchanged layout-specific
   field reader supplies the optional child span, in any layout. The proof
   below does not assume that a child is present or has the right width. -/
namespace Nonce

abbrev Bytes := Nat → Fin 256
abbrev Reader := Bytes → Nat → Nat → Nat → Option Nat

-- The generic Norito little-endian specification, low digit first.
def leValue (data : Bytes) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (data pos).val + 256 * leValue data (pos + 1) n

def weighted (data : Bytes) (pos : Nat) : Nat :=
  (data pos).val + (data (pos + 1)).val * 256 +
  (data (pos + 2)).val * 65536 + (data (pos + 3)).val * 16777216

theorem four_digits (data : Bytes) (pos : Nat) :
    leValue data pos 4 = weighted data pos := by
  simp only [leValue, weighted, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem fits_u32 (data : Bytes) (pos : Nat) :
    weighted data pos < 2 ^ 32 := by
  unfold weighted
  omega

theorem all_zero (data : Bytes) (pos : Nat) :
    weighted data pos = 0 ↔
      (data pos).val = 0 ∧ (data (pos + 1)).val = 0 ∧
      (data (pos + 2)).val = 0 ∧ (data (pos + 3)).val = 0 := by
  unfold weighted
  omega

-- The old read_word / read_nonzero path allows a fitting prefix. The
-- transaction reader then requires that the returned cursor equal stop.
def generic (data : Bytes) (len pos stop : Nat) : Option Nat :=
  if stop ≤ len ∧ pos ≤ stop ∧ 4 ≤ stop - pos then
    let n := leValue data pos 4
    if n = 0 then none else if pos + 4 = stop then some n else none
  else none

def direct (data : Bytes) (len pos stop : Nat) : Option Nat :=
  if pos > stop ∨ stop > len ∨ stop - pos ≠ 4 then none
  else
    let n := weighted data pos
    if n = 0 then none else some n

theorem same_reader (data : Bytes) (len pos stop : Nat) :
    generic data len pos stop = direct data len pos stop := by
  simp only [generic, direct, four_digits]
  (repeat' split) <;> first | rfl | omega

theorem direct_exact (data : Bytes) (len pos stop value : Nat) :
    direct data len pos stop = some value ↔
      pos + 4 = stop ∧ stop ≤ len ∧ 0 < value ∧ value = weighted data pos := by
  unfold direct
  (repeat' split) <;> simp <;> omega

-- The span is the result of the unchanged field decoder for a present
-- option. The tag and extent of an absent option need no child decoder.
def optional (read : Reader) (data : Bytes) (len start stop : Nat)
    (child : Option (Nat × Nat)) : Option Nat :=
  if stop > len ∨ start ≥ stop ∨ (data start).val > 1 then none
  else if (data start).val = 0 then
    if start + 1 = stop then some 0 else none
  else
    match child with
    | none => none
    | some (pos, next) => if next = stop then read data len pos next else none

theorem same_option (data : Bytes) (len start stop : Nat) (child : Option (Nat × Nat)) :
    optional generic data len start stop child = optional direct data len start stop child := by
  have equal : generic = direct := by
    funext d n p e
    exact same_reader d n p e
  rw [equal]

theorem absent_exact (data : Bytes) (len start stop : Nat) (child : Option (Nat × Nat)) :
    optional direct data len start stop child = some 0 ↔
      stop ≤ len ∧ start + 1 = stop ∧ (data start).val = 0 := by
  cases child with
  | none =>
    simp only [optional]
    (repeat' split) <;> simp <;> omega
  | some pair =>
    obtain ⟨pos, next⟩ := pair
    simp only [optional]
    (repeat' split) <;> simp [direct_exact] <;> omega

theorem present_exact (data : Bytes) (len start stop pos next value : Nat) (positive : 0 < value) :
    optional direct data len start stop (some (pos, next)) = some value ↔
      start < stop ∧ stop ≤ len ∧ (data start).val = 1 ∧ next = stop ∧
      pos + 4 = stop ∧ value = weighted data pos := by
  simp only [optional]
  (repeat' split) <;> simp [direct_exact] <;> omega

theorem zero_rejected (data : Bytes) (len start stop pos next : Nat)
    (tag : (data start).val = 1) (zero : weighted data pos = 0) :
    optional direct data len start stop (some (pos, next)) = none := by
  simp [optional, tag, direct, zero]

end Nonce
