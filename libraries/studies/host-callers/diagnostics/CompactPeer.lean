import CompactSignature

/- Compact PeerId and single-controller key records. Natural offsets describe a
   window of a bounded input. This checks framing and the secp256k1 prefix only. -/
namespace CompactPeer
open CompactSignature (Wire little groups varBytes)

abbrev Key (width : Nat) := Fin width → Fin 256

def supported (width tag : Nat) : Prop :=
  (width = 32 ∧ tag = 0) ∨ (width = 33 ∧ tag = 1) ∨ (width = 48 ∧ tag = 2)

-- A compact field encloses an eight-byte count, a one-element algorithm
-- array and a key array. Both arrays have individually framed elements.
def norito (data : Wire) (len start stop width tag : Nat) (key : Key width) : Prop :=
  ∃ first, start < first ∧ first ≤ stop ∧ stop ≤ len ∧
    first = start + groups (stop - first) ∧ varBytes data start (stop - first) ∧
    little data first 8 = width + 1 ∧
    little data (first + 8) 1 = 1 ∧ (data (first + 9)).val = tag ∧
    first + 8 + 2 + width * 2 = stop ∧
    (∀ k : Fin width, little data (first + 10 + k.val * 2) 1 = 1 ∧
      key k = data (first + 10 + (k.val + 1) * 2 - 1)) ∧
    (tag = 1 → ∃ k : Fin width, k.val = 0 ∧ ((key k).val = 2 ∨ (key k).val = 3))

def direct (data : Wire) (len start stop width tag : Nat) (key : Key width) : Prop :=
  stop = start + 11 + 2 * width ∧ stop ≤ len ∧
    (data start).val = 10 + 2 * width ∧ (data (start + 1)).val = width + 1 ∧
    (data (start + 2)).val = 0 ∧ (data (start + 3)).val = 0 ∧
    (data (start + 4)).val = 0 ∧ (data (start + 5)).val = 0 ∧
    (data (start + 6)).val = 0 ∧ (data (start + 7)).val = 0 ∧
    (data (start + 8)).val = 0 ∧ (data (start + 9)).val = 1 ∧
    (data (start + 10)).val = tag ∧
    (∀ k : Fin width, (data (start + 11 + 2 * k.val)).val = 1 ∧ key k = data (start + 12 + 2 * k.val)) ∧
    (tag = 1 → (data (start + 12)).val = 2 ∨ (data (start + 12)).val = 3)

theorem count (data : Wire) (start n : Nat) (h : n < 256) :
    little data (start + 1) 8 = n ↔
    (data (start + 1)).val = n ∧ (data (start + 2)).val = 0 ∧ (data (start + 3)).val = 0 ∧
    (data (start + 4)).val = 0 ∧ (data (start + 5)).val = 0 ∧
    (data (start + 6)).val = 0 ∧ (data (start + 7)).val = 0 ∧ (data (start + 8)).val = 0 := by
  simp [little, Nat.add_assoc]
  omega

theorem equivalent (data : Wire) (len start stop width tag : Nat) (key : Key width)
    (valid : supported width tag) :
    norito data len start stop width tag key ↔ direct data len start stop width tag key := by
  unfold supported at valid
  have small : 10 + 2 * width < 128 := by omega
  have digits : groups (10 + 2 * width) = 1 := by rw [groups, if_pos small]
  have bytes : varBytes data start (10 + 2 * width) ↔ (data start).val = 10 + 2 * width := by
    rw [varBytes, if_pos small]
  have size := count data start (width + 1) (by omega)
  have items (k : Fin width) :
      (little data (start + 1 + 10 + k.val * 2) 1 = 1 ∧
        key k = data (start + 1 + 10 + (k.val + 1) * 2 - 1)) ↔
      (data (start + 11 + 2 * k.val)).val = 1 ∧ key k = data (start + 12 + 2 * k.val) := by
    rw [show start + 1 + 10 + (k.val + 1) * 2 - 1 = start + 12 + 2 * k.val by omega]
    simp [little, Nat.mul_comm k.val]
  constructor
  · rintro ⟨first, _, _, bound, offset, field, n, marker, algorithm, extent, keys, prefixOK⟩
    have length : stop - first = 10 + 2 * width := by omega
    rw [length, digits] at offset
    rw [length, bytes] at field
    subst first
    rcases size.mp n with ⟨a, b, c, d, e, f, g, h⟩
    refine ⟨by omega, bound, field, a, b, c, d, e, f, g, h, by simpa [little] using marker,
            algorithm, fun k => (items k).mp (keys k), ?_⟩
    intro secp
    obtain ⟨k, zero, value⟩ := prefixOK secp
    simpa [((items k).mp (keys k)).2, zero] using value
  · rintro ⟨extent, bound, field, a, b, c, d, e, f, g, h, marker, algorithm, keys, prefixOK⟩
    have length : stop - (start + 1) = 10 + 2 * width := by omega
    refine ⟨start + 1, by omega, by omega, bound, by rw [length, digits], by rwa [length, bytes],
            size.mpr ⟨a, b, c, d, e, f, g, h⟩, by simpa [little] using marker,
            algorithm, by omega, fun k => (items k).mpr (keys k), ?_⟩
    intro secp
    let k : Fin width := ⟨0, by omega⟩
    refine ⟨k, rfl, ?_⟩
    rw [(keys k).2]
    simpa [k] using prefixOK secp

theorem unique (data : Wire) (len start stop width tag : Nat) (a b : Key width)
    (valid : supported width tag) (ha : norito data len start stop width tag a)
    (hb : direct data len start stop width tag b) : a = b := by
  have extract (key : Key width) (h : direct data len start stop width tag key) (k : Fin width) :
      key k = data (start + 12 + 2 * k.val) := by
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, pairs, _⟩
    exact (pairs k).2
  funext k
  exact (extract a ((equivalent _ _ _ _ _ _ _ valid).mp ha) k).trans (extract b hb k).symm

end CompactPeer
