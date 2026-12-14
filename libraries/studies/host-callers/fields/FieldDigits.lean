import Lean

/- An independent integer model of the digit operations in the blst and
   curve25519_dalek trials. The hypotheses describe the input widths
   and the equations of the carry passes. No compiler or Core semantics
   are assumed to have been proved here. -/
namespace FieldDigits

theorem multiply_digit {a b d c : Int}
    (ha : 0 ≤ a ∧ a < 4294967296) (hb : 0 ≤ b ∧ b < 4294967296)
    (hd : 0 ≤ d ∧ d < 4294967296) (hc : 0 ≤ c ∧ c < 4294967296) :
    let v := a * b + d + c
    0 ≤ v ∧ v < 18446744073709551616 ∧
    0 ≤ v / 4294967296 ∧ v / 4294967296 < 4294967296 ∧
    v = v / 4294967296 * 4294967296 + v % 4294967296 := by
  have lo := Int.mul_nonneg ha.1 hb.1
  have hi := Int.mul_le_mul (show a ≤ 4294967295 by omega)
    (show b ≤ 4294967295 by omega) hb.1 (by decide)
  dsimp only
  omega

theorem subtract_digit {a b borrow : Int}
    (ha : 0 ≤ a ∧ a < 4294967296) (hb : 0 ≤ b ∧ b < 4294967296)
    (hc : 0 ≤ borrow ∧ borrow ≤ 1) :
    let v := 4294967296 + a - b - borrow
    let next := if v < 4294967296 then (1 : Int) else 0
    0 ≤ v ∧ v < 8589934592 ∧ next = 1 - v / 4294967296 ∧
    a - b - borrow = v % 4294967296 - next * 4294967296 := by
  dsimp only
  split <;> omega

-- MODULUS[0] = 0xffffaaab. Adding q times the modulus clears the
-- current digit, so dividing this sum by the radix loses no bits.
theorem montgomery_cancellation (d : Int) :
    let q := d * 4294770685 % 4294967296
    (d + q * 4294945451) % 4294967296 = 0 := by
  dsimp only
  have h := Int.ediv_mul_add_emod (d * 4294770685) 4294967296
  have k : d + d * 4294770685 * 4294945451 = d * 4294748841 * 4294967296 := by omega
  omega

-- The two radix choices alternate. Split each possibly full u64 limb
-- before adding the incoming carry, then recombine the two high parts.
theorem propagate {x c base : Int} (hx : 0 ≤ x ∧ x < 18446744073709551616)
    (hc : 0 ≤ c ∧ c ≤ 1099511627776) (hb : base = 67108864 ∨ base = 33554432) :
    let sum := x % base + c
    let next := x / base + sum / base
    0 ≤ sum ∧ sum < 2199023255552 ∧ 0 ≤ next ∧ next ≤ 1099511627776 ∧
    next = (x + c) / base ∧ sum % base = (x + c) % base := by
  rcases hb with rfl | rfl <;> dsimp only <;> omega

def radix : Int := 2 ^ 255

-- Given the value left by the first pass and its carry, account for
-- both folds by 19. Even if the second pass wraps, the third cannot.
theorem fold {low carry : Int} (hl : 0 ≤ low ∧ low < radix)
    (hc : 0 ≤ carry ∧ carry ≤ 1099511627776) :
    let second := low + 19 * carry
    let third := second % radix + 19 * (second / radix)
    let reduced := if third + 19 ≥ radix then (third + 19) % radix else third
    0 ≤ second / radix ∧ second / radix ≤ 1 ∧
    0 ≤ third ∧ third < radix ∧
    reduced = (low + radix * carry) % (radix - 19) := by
  unfold radix at *
  dsimp only
  split <;> omega

-- A lane is a (word, base) pair, in little-endian order. Keep the
-- final carry separate from the integer represented by the low digits.
abbrev Lane := Int × Int

def value : List Lane → Int
  | [] => 0
  | (x, b) :: xs => x + b * value xs

def span : List Int → Int
  | [] => 1
  | b :: bs => b * span bs

def pass : List Lane → Int → Int × Int
  | [], c => (0, c)
  | (x, b) :: xs, c =>
    let sum := x % b + c
    let rest := pass xs (x / b + sum / b)
    (sum % b + b * rest.1, rest.2)

def valid (xs : List Lane) : Prop :=
  ∀ p ∈ xs, (0 ≤ p.1 ∧ p.1 < 18446744073709551616) ∧ (p.2 = 67108864 ∨ p.2 = 33554432)

theorem pass_exact (xs : List Lane) (hx : valid xs) (c : Int) (hc : 0 ≤ c ∧ c ≤ 1099511627776) :
    let result := pass xs c
    let width := span (xs.map Prod.snd)
    0 ≤ result.1 ∧ result.1 < width ∧
    0 ≤ result.2 ∧ result.2 ≤ 1099511627776 ∧
    value xs + c = result.1 + width * result.2 := by
  induction xs generalizing c with
  | nil => simp [pass, value, span, hc.1, hc.2]
  | cons lane xs ih =>
    rcases lane with ⟨x, b⟩
    have ⟨hx0, hb⟩ := hx (x, b) (by simp)
    have tail : valid xs := fun p hp => hx p (List.mem_cons_of_mem _ hp)
    dsimp only at hx0 hb
    have hp := propagate hx0 hc hb
    dsimp only at hp
    have h := ih tail _ ⟨hp.2.2.1, hp.2.2.2.1⟩
    dsimp only [pass, value, List.map_cons, span]
    dsimp only at h
    have decomp := h.2.2.2.2
    rcases hb with rfl | rfl
    all_goals
      rw [Int.mul_assoc]
      omega

def bases : List Int := [67108864, 33554432, 67108864, 33554432, 67108864,
                         33554432, 67108864, 33554432, 67108864, 33554432]

-- The final passes are modeled as ordinary radix splits. Starting with
-- arbitrary u64 lanes, the propagated carry and low digits determine
-- the canonical residue of the whole ten-lane input.
theorem normalization (xs : List Lane) (hx : valid xs) (hb : xs.map Prod.snd = bases) :
    let first := pass xs 0
    let second := first.1 + 19 * first.2
    let third := second % radix + 19 * (second / radix)
    (if third + 19 ≥ radix then (third + 19) % radix else third) = value xs % (radix - 19) := by
  have hw : span (xs.map Prod.snd) = radix := by rw [hb]; decide
  have h := pass_exact xs hx 0 (by decide)
  dsimp only at h
  rw [hw, Int.add_zero] at h
  have result := fold ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2.1⟩
  rw [h.2.2.2.2]
  exact result.2.2.2.2

-- With normalized inputs a single weighted product is bounded by a
-- factor of 38, even when both the odd offset and wrap factors apply.
theorem row_bound {x y : Int} (hx : 0 ≤ x ∧ x < 67108864) (hy : 0 ≤ y ∧ y < 67108864) :
    0 ≤ (2 * x) * (19 * y) ∧ (2 * x) * (19 * y) * 10 < 2 ^ 61 := by
  have lo := Int.mul_nonneg hx.1 hy.1
  have hi := Int.mul_le_mul (show x ≤ 67108863 by omega) (show y ≤ 67108863 by omega)
    hy.1 (by decide)
  rw [Int.mul_assoc, ← Int.mul_assoc x, Int.mul_comm x 19, Int.mul_assoc 19]
  omega

def offset (i : Nat) := (51 * i + 1) / 2

-- For each output row i and left digit j, the implementation reads
-- columns[i + 10 - j]. A low column wraps at bit 255.
theorem convolution_offsets : ∀ i j : Fin 10,
    let k := i.val + 10 - j.val
    offset j.val + offset (k % 10) =
      offset i.val + (if i.val % 2 = 0 ∧ j.val % 2 = 1 then 1 else 0) +
      (if k < 10 then 255 else 0) := by decide

theorem scalar_digit {a b d c : Int}
    (ha : 0 ≤ a ∧ a ≤ 255) (hb : 0 ≤ b ∧ b ≤ 255)
    (hd : 0 ≤ d ∧ d ≤ 255) (hc : 0 ≤ c ∧ c ≤ 255) :
    let v := a * b + d + c
    0 ≤ v ∧ v ≤ 65535 ∧ 0 ≤ v / 256 ∧ v / 256 ≤ 255 ∧
    v = v / 256 * 256 + v % 256 := by
  have lo := Int.mul_nonneg ha.1 hb.1
  have hi := Int.mul_le_mul ha.2 hb.2 hb.1 (by decide)
  dsimp only
  omega

end FieldDigits
