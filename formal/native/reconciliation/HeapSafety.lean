import Std

/-! Safety of indirect accesses through the Sail model's register roots.

All ranges are half-open. A Region describes one allocation in a single
snapshot. The live window may be narrower than its reservation. No byte
can be borrowed from padding or a neighbor. This module reasons about
the allocation records supplied by the monitor, independently of their
extraction and the C runtime's correspondence to them. -/
namespace NiuePay.HeapSafety
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Region where
  owner : Nat
  kind : Nat
  parent : Nat
  id : Nat
  base : Nat
  size : Nat
  alignment : Nat
  start : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def Good (r : Region) : Prop :=
  r.owner < 1391 ∧ r.kind < 4 ∧ 0 < r.id ∧ r.id < 2^64 ∧
  0 < r.base ∧ 0 < r.size ∧ r.base + r.size ≤ 2^64 ∧
  (r.alignment = 1 ∨ r.alignment = 2 ∨ r.alignment = 4 ∨ r.alignment = 8 ∨ r.alignment = 16) ∧
  r.base % r.alignment = 0 ∧ r.start % r.alignment = 0 ∧
  r.base ≤ r.start ∧ r.start + r.bytes ≤ r.base + r.size

instance (r : Region) : Decidable (Good r) := by unfold Good; infer_instance

def Inside (r : Region) (addr n : Nat) : Prop :=
  0 < n ∧ r.start ≤ addr ∧ addr+n ≤ r.start+r.bytes

instance (r : Region) (addr n : Nat) : Decidable (Inside r addr n) :=
  by unfold Inside; infer_instance

def Apart (a b : Region) : Prop :=
  a.base + a.size ≤ b.base ∨ b.base + b.size ≤ a.base

structure Valid (xs : List Region) : Prop where
  fits : ∀ r ∈ xs, Good r
  separate : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → Apart a b
  identity : ∀ a ∈ xs, ∀ b ∈ xs, a.id = b.id → a = b

/-- Address resolution checks the requested owner and the complete
access before doing any pointer arithmetic at machine width. -/
def resolve (xs : List Region) (owner addr n : Nat) : Option Nat :=
  if xs.any (fun r => decide (r.owner = owner ∧ Inside r addr n)) then some addr else none

variable {xs : List Region} {owner addr n a other pos m b i j : Nat}

theorem resolved : resolve xs owner addr n = some a ↔
    addr = a ∧ ∃ r ∈ xs, r.owner = owner ∧ Inside r a n := by
  simp only [resolve,List.any_eq_true,decide_eq_true_eq]
  split
  next hit =>
    simp only [Option.some.injEq]
    exact ⟨fun h => ⟨h,h ▸ hit⟩,And.left⟩
  next miss =>
    constructor
    · intro h; cases h
    · rintro ⟨rfl,hit⟩; exact (miss hit).elim

theorem byte {r : Region} (g : Good r) (hit : Inside r a n) (hi : i < n) :
    r.base ≤ a+i ∧ a+i < r.base+r.size ∧ a+i < 2^64 := by
  unfold Inside at hit
  unfold Good at g
  omega

theorem bounded (v : Valid xs) (ok : resolve xs owner addr n = some a) (hi : i < n) :
    a+i < 2^64 := by
  obtain ⟨_,r,mem,_,hit⟩ := resolved.mp ok
  exact (byte (v.fits _ mem) hit hi).2.2

theorem noWrap (v : Valid xs) (ok : resolve xs owner addr n = some a) (hi : i < n) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = a+i := by
  have bound := bounded v ok hi
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a < 2^64 by omega),
      Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt bound]

theorem unique {x y : Region} (v : Valid xs) (hx : x ∈ xs) (hy : y ∈ xs)
    (px : Inside x a n) (py : Inside y b m) (hi : i < n) (hj : j < m)
    (same : a+i = b+j) : x = y := by
  apply Classical.byContradiction
  intro different
  have sep := v.separate x hx y hy different
  have left := byte (v.fits _ hx) px hi
  have right := byte (v.fits _ hy) py hj
  unfold Apart at sep
  omega

theorem disjoint (v : Valid xs) (ok : resolve xs owner addr n = some a)
    (alt : resolve xs other pos m = some b) (diff : owner ≠ other) (hi : i < n) (hj : j < m) :
    a+i ≠ b+j := by
  obtain ⟨_,x,hx,rx,px⟩ := resolved.mp ok
  obtain ⟨_,y,hy,ry,py⟩ := resolved.mp alt
  intro eq
  exact diff (rx.symm.trans ((congrArg Region.owner (unique v hx hy px py hi hj eq)).trans ry))

abbrev Memory := Nat → BitVec 8

def write (before : Memory) (a n : Nat) (data : Memory) : Memory :=
  fun p => if a ≤ p ∧ p < a+n then data (p-a) else before p

theorem written (before data : Memory) (a : Nat) (hi : i < n) :
    write before a n data (a+i) = data i := by
  rw [write, if_pos (by omega),Nat.add_sub_cancel_left]

theorem frame (v : Valid xs) (ok : resolve xs owner addr n = some a)
    (alt : resolve xs other pos m = some b) (diff : owner ≠ other) (hj : j < m)
    (before data : Memory) : write before a n data (b+j) = before (b+j) := by
  apply if_neg
  intro inside
  exact disjoint v ok alt diff (i := b+j-a) (by omega) hj (by omega)

/-- Extend ordinary address resolution with a non-reusable allocation
identity. A raw address alone cannot reject a stale pointer after reuse. -/
def redeem (xs : List Region) (owner id addr n : Nat) : Option Nat :=
  if xs.any (fun r => decide (r.id = id ∧ r.owner = owner ∧ Inside r addr n)) then
    some addr else none

theorem redeemed {id : Nat} : redeem xs owner id addr n = some a ↔
    addr = a ∧ ∃ r ∈ xs, r.id = id ∧ r.owner = owner ∧ Inside r a n := by
  simp only [redeem,List.any_eq_true,decide_eq_true_eq]
  split
  next hit =>
    simp only [Option.some.injEq]
    exact ⟨fun h => ⟨h,h ▸ hit⟩,And.left⟩
  next miss =>
    constructor
    · intro h; cases h
    · rintro ⟨rfl,hit⟩; exact (miss hit).elim

theorem live {id : Nat} (ok : redeem xs owner id addr n = some a) :
    resolve xs owner addr n = some a := by
  obtain ⟨eq,r,h,_,root,hit⟩ := redeemed.mp ok
  exact resolved.mpr ⟨eq,r,h,root,hit⟩

theorem retired {id : Nat} (dead : ∀ r ∈ xs, r.id ≠ id) :
    redeem xs owner id addr n = none := by
  rw [redeem,if_neg]
  simp only [List.any_eq_true,decide_eq_true_eq]
  rintro ⟨r,mem,eq,_⟩
  exact dead _ mem eq

#print axioms resolved
#print axioms byte
#print axioms bounded
#print axioms noWrap
#print axioms unique
#print axioms disjoint
#print axioms written
#print axioms frame
#print axioms redeemed
#print axioms live
#print axioms retired
end NiuePay.HeapSafety
