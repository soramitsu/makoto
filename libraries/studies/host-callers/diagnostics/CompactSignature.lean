import Lean

/- Independent model of signed_payload::decode_signature. Read positions
   are natural numbers. The length is explicit and bytes after the extent
   are irrelevant. The Norito relation uses canonical compact fields,
   eight-byte little-endian counts and the compact array stride. -/
namespace CompactSignature

abbrev Wire := Nat → Fin 256
abbrev Signature := Fin 64 → Fin 256

def little (data : Wire) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (data start).val + 256 * little data (start + 1) n

def groups (n : Nat) : Nat :=
  if n < 128 then 1 else 1 + groups (n / 128)
termination_by n
decreasing_by omega

def varBytes (data : Wire) (start n : Nat) : Prop :=
  if n < 128 then (data start).val = n
  else (data start).val = 128 + n % 128 ∧ varBytes data (start + 1) (n / 128)
termination_by n
decreasing_by omega

-- The field and the array must each consume their entire enclosing extent.
def norito (data : Wire) (len : Nat) (sig : Signature) : Prop :=
  ∃ first, 0 < first ∧ first ≤ len ∧
    first = groups (len - first) ∧ varBytes data 0 (len - first) ∧
    first + 8 ≤ len ∧ little data first 8 = 64 ∧
    first + 8 + 64 * 2 = len ∧
    ∀ k : Fin 64, little data (first + 8 + k.val * 2) 1 = 1 ∧
      sig k = data (first + 8 + (k.val + 1) * 2 - 1)

def compact (data : Wire) (len : Nat) (sig : Signature) : Prop :=
  len = 138 ∧ (data 0).val = 136 ∧ (data 1).val = 1 ∧
    (data 2).val = 64 ∧ (data 3).val = 0 ∧ (data 4).val = 0 ∧
    (data 5).val = 0 ∧ (data 6).val = 0 ∧ (data 7).val = 0 ∧
    (data 8).val = 0 ∧ (data 9).val = 0 ∧
    ∀ k : Fin 64, (data (10 + 2 * k.val)).val = 1 ∧ sig k = data (11 + 2 * k.val)

theorem count (data : Wire) :
    little data 2 8 = 64 ↔
    (data 2).val = 64 ∧ (data 3).val = 0 ∧ (data 4).val = 0 ∧
    (data 5).val = 0 ∧ (data 6).val = 0 ∧ (data 7).val = 0 ∧
    (data 8).val = 0 ∧ (data 9).val = 0 := by
  simp [little]
  omega

theorem lengthBytes (data : Wire) :
    varBytes data 0 136 ↔ (data 0).val = 136 ∧ (data 1).val = 1 := by
  rw [varBytes, if_neg (by decide), varBytes, if_pos (by decide)]

theorem elements (data : Wire) (sig : Signature) (k : Fin 64) :
    (little data (2 + 8 + k.val * 2) 1 = 1 ∧ sig k = data (2 + 8 + (k.val + 1) * 2 - 1)) ↔
      (data (10 + 2 * k.val)).val = 1 ∧ sig k = data (11 + 2 * k.val) := by
  rw [show 2 + 8 + (k.val + 1) * 2 - 1 = 11 + 2 * k.val by omega]
  simp [little, Nat.mul_comm k.val]

theorem equivalent (data : Wire) (len : Nat) (sig : Signature) :
    norito data len sig ↔ compact data len sig := by
  have width : groups 136 = 2 := by
    rw [groups, if_neg (by decide), groups, if_pos (by decide)]
  constructor
  · rintro ⟨first, _, _, digits, bytes, _, size, extent, items⟩
    have length : len - first = 136 := by omega
    rw [length, width] at digits
    rw [length, lengthBytes] at bytes
    subst first
    rcases (count data).mp size with ⟨a, b, c, d, e, f, g, h⟩
    exact ⟨by omega, bytes.1, bytes.2, a, b, c, d, e, f, g, h, fun k => (elements ..).mp (items k)⟩
  · rintro ⟨rfl, x, y, a, b, c, d, e, f, g, h, items⟩
    exact ⟨2, by decide, by decide, width.symm, (lengthBytes data).mpr ⟨x, y⟩, by decide,
           (count data).mpr ⟨a, b, c, d, e, f, g, h⟩, rfl, fun k => (elements ..).mpr (items k)⟩

theorem unique (data : Wire) (len : Nat) (a b : Signature)
    (ha : norito data len a) (hb : compact data len b) : a = b := by
  have extract (s : Signature) (hs : compact data len s) (k : Fin 64) :
      s k = data (11 + 2 * k.val) := by
    rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, items⟩
    exact (items k).2
  funext k
  exact (extract a ((equivalent ..).mp ha) k).trans (extract b hb k).symm

end CompactSignature
