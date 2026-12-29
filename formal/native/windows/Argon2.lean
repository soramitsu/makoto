/- Argon2id. Model the uint32_t host guard, OpenSSL's segment sizing,
   and PERMUTATION_P on sixteen uint64_t words. The specification follows
   RFC 9106 sections 3.1, 3.2 and 3.6. No provider calls are assumed to
   succeed. The C correspondence is checked by provider_cases/src/source.mkt. -/
import Std

namespace Windows.Argon2

-- Host scalar parameters after checking argument and output lengths.
def accepted (m t p : Nat) : Prop :=
  t ≠ 0 ∧ p ≠ 0 ∧ p ≤ 0xffffff ∧ (8 * p) % 2^32 ≤ m

theorem admitted (m t p : Nat) :
    accepted m t p ↔ 0 < t ∧ 1 ≤ p ∧ p < 2^24 ∧ 8 * p ≤ m := by
  by_cases h : p ≤ 0xffffff
  · unfold accepted
    rw [Nat.mod_eq_of_lt (show 8 * p < 2^32 by omega)]
    omega
  · unfold accepted
    omega

structure Layout where
  segment : Nat
  lane : Nat
  blocks : Nat

def layout (m p : Nat) : Layout :=
  let w := 2^32
  let minimum := (2 * 4 * p) % w
  let memory := if m < minimum then minimum else m
  let count := (p * 4) % w
  let segment := memory / count
  ⟨segment, segment * 4 % w, segment * count % w⟩

-- The rounded memory is the largest whole number of four-segment lanes
-- fitting the cost. No narrowing wraps. Each lane has room for B[i,0:1].
theorem layout_correct (m t p : Nat) (width : m < 2^32) (ok : accepted m t p) :
    let s := layout m p
    2 ≤ s.segment ∧ s.lane = s.segment * 4 ∧ s.blocks = s.lane * p ∧
    s.blocks ≤ m ∧ m < s.blocks + 4 * p := by
  obtain ⟨_, hp, upper, lower⟩ := (admitted m t p).mp ok
  have pos : 0 < p * 4 := by omega
  have minseg : 2 ≤ m / (p * 4) := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have bound := Nat.div_mul_le_self m (p * 4)
  have small : m / (p * 4) * 4 ≤ m :=
    Nat.le_trans (Nat.mul_le_mul_left _ (show 4 ≤ p * 4 by omega)) bound
  have rem := Nat.mod_add_div m (p * 4)
  rw [Nat.mul_comm (p * 4)] at rem
  have := Nat.mod_lt m pos
  simp only [layout, Nat.mod_eq_of_lt (show 2 * 4 * p < 2^32 by omega),
    if_neg (show ¬m < 2 * 4 * p by omega), Nat.mod_eq_of_lt (show p * 4 < 2^32 by omega),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small width), Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound width)]
  exact ⟨minseg, True.intro, by rw [Nat.mul_assoc, Nat.mul_comm 4], bound, by omega⟩

abbrev Word := BitVec 64
structure Four where
  a : Word
  b : Word
  c : Word
  d : Word
  deriving BEq

structure Matrix where
  a : Four
  b : Four
  c : Four
  d : Four
  deriving BEq

namespace Spec

-- The integer formula includes the full product before reducing modulo 2^64.
def add (x y : Word) : Word :=
  BitVec.ofNat 64 (x.toNat + y.toNat + 2 * (x.toNat % 2^32) * (y.toNat % 2^32))

def half (i j : Nat) (q : Four) : Four :=
  let a := add q.a q.b
  let d := (q.d ^^^ a).rotateRight i
  let c := add q.c d
  ⟨a, (q.b ^^^ c).rotateRight j, c, d⟩

def gb (q : Four) := half 16 63 (half 32 24 q)

-- First apply GB to the columns in parallel. Shift rows left by their
-- row number to make the diagonals into columns, then undo that shift.
def transpose (s : Matrix) : Matrix :=
  ⟨⟨s.a.a, s.b.a, s.c.a, s.d.a⟩, ⟨s.a.b, s.b.b, s.c.b, s.d.b⟩,
   ⟨s.a.c, s.b.c, s.c.c, s.d.c⟩, ⟨s.a.d, s.b.d, s.c.d, s.d.d⟩⟩

def columns (s : Matrix) : Matrix :=
  let t := transpose s
  transpose ⟨gb t.a, gb t.b, gb t.c, gb t.d⟩

def shift (v : Four) : Four := ⟨v.b, v.c, v.d, v.a⟩

def permutation (s : Matrix) : Matrix :=
  let t := columns s
  let u := columns ⟨t.a, shift t.b, shift (shift t.c), shift (shift (shift t.d))⟩
  ⟨u.a, shift (shift (shift u.b)), shift (shift u.c), shift u.d⟩

end Spec

namespace Provider

def add (x y : Word) : Word :=
  x + y + 2 * ((x &&& 0xffffffff) * (y &&& 0xffffffff))

def rotr (x : Word) (c : Nat) := (x >>> c) ||| (x <<< (64 - c))

def g (q : Four) : Four :=
  let a := add q.a q.b
  let d := rotr (q.d ^^^ a) 32
  let c := add q.c d
  let b := rotr (q.b ^^^ c) 24
  let a := add a b
  let d := rotr (d ^^^ a) 16
  let c := add c d
  let b := rotr (b ^^^ c) 63
  ⟨a, b, c, d⟩

-- Each binding models one in-place G call. The source check compares
-- these index tuples with the eight calls in the pinned provider.
def schedule (f : Four → Four) (s : Matrix) : Matrix :=
  let ⟨v0,v1,v2,v3⟩ := s.a
  let ⟨v4,v5,v6,v7⟩ := s.b
  let ⟨v8,v9,v10,v11⟩ := s.c
  let ⟨v12,v13,v14,v15⟩ := s.d
  let ⟨v0,v4,v8,v12⟩ := f ⟨v0,v4,v8,v12⟩
  let ⟨v1,v5,v9,v13⟩ := f ⟨v1,v5,v9,v13⟩
  let ⟨v2,v6,v10,v14⟩ := f ⟨v2,v6,v10,v14⟩
  let ⟨v3,v7,v11,v15⟩ := f ⟨v3,v7,v11,v15⟩
  let ⟨v0,v5,v10,v15⟩ := f ⟨v0,v5,v10,v15⟩
  let ⟨v1,v6,v11,v12⟩ := f ⟨v1,v6,v11,v12⟩
  let ⟨v2,v7,v8,v13⟩ := f ⟨v2,v7,v8,v13⟩
  let ⟨v3,v4,v9,v14⟩ := f ⟨v3,v4,v9,v14⟩
  ⟨⟨v0,v1,v2,v3⟩, ⟨v4,v5,v6,v7⟩, ⟨v8,v9,v10,v11⟩, ⟨v12,v13,v14,v15⟩⟩

end Provider

theorem mask (x : Word) : BitVec.ofNat 64 (x.toNat % 2^32) = x &&& 0xffffffff := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x.toNat % 2^32 < 2^64 by omega),
    BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 32).symm

theorem add_correct (x y : Word) : Provider.add x y = Spec.add x y := by
  unfold Provider.add Spec.add
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_mul,
    mask, mask, BitVec.mul_assoc]
  simp

theorem g_correct (q : Four) : Provider.g q = Spec.gb q := by
  simp only [Provider.g, add_correct, Spec.gb, Spec.half, Provider.rotr, BitVec.rotateRight_def]

theorem permutation_correct (s : Matrix) : Provider.schedule Provider.g s = Spec.permutation s := by
  rw [funext g_correct]
  rfl

end Windows.Argon2
