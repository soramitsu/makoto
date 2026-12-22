import Std
namespace NiuePay.SemanticsPending
set_option autoImplicit false

/- Finite byte writes at LP64 addresses. Addresses outside the footprint
   can be observed, including the flag and the live exception payload.
   A region may be replaced between primitives, as with realloc. -/

structure Span where
  base : Nat
  size : Nat

def Contains (p : Span) (x : Nat) : Prop :=
  p.base ≤ x ∧ x < p.base + p.size

def Disjoint (p q : Span) : Prop :=
  p.base + p.size ≤ q.base ∨ q.base + q.size ≤ p.base

abbrev Heap := Nat → Option UInt8

structure Write where
  region : Span
  offset : Nat
  bytes : List (Option UInt8)

def fits (w : Write) : Bool :=
  w.region.base + w.region.size ≤ 2^64 && w.offset + w.bytes.length ≤ w.region.size

def address (w : Write) (i : Nat) :=
  (w.region.base + w.offset + i) % 2^64

def store (h : Heap) (a : Nat) (v : Option UInt8) : Heap :=
  fun x => if x = a then v else h x

def applyBytes (a : Nat) (h : Heap) : List (Option UInt8) → Heap
  | [] => h
  | b::bs => applyBytes ((a+1)%2^64) (store h a b) bs

def perform (h : Heap) (w : Write) := applyBytes (address w 0) h w.bytes

theorem member (w : Write) (fit : fits w) {i : Nat} (step : i < w.bytes.length) :
    Contains w.region (address w i) := by
  simp [fits] at fit
  unfold Contains address
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem frameBytes (a x : Nat) (h : Heap) (bs : List (Option UInt8))
    (apart : ∀ i, i < bs.length → x ≠ (a+i)%2^64) (valid : a < 2^64) :
    applyBytes a h bs x = h x := by
  induction bs generalizing a h with
  | nil => rfl
  | cons b bs ih =>
    have first := apart 0 (by simp)
    rw [Nat.add_zero,Nat.mod_eq_of_lt valid] at first
    rw [applyBytes,ih _ _ _ (Nat.mod_lt _ (by decide))]
    · simp [store,first]
    · intro i hi
      rw [Nat.mod_add_mod]
      rw [show a+1+i = a+(i+1) by omega]
      exact apart (i+1) (by simpa using hi)

theorem frame (w : Write) (fit : fits w) (visible : Span) (sep : Disjoint w.region visible)
    (h : Heap) (x : Nat) (seen : Contains visible x) : perform h w x = h x := by
  apply frameBytes
  · intro i hi eq
    have inRange := member w fit hi
    unfold address at eq inRange
    rw [Nat.add_zero,Nat.mod_add_mod] at eq
    unfold Contains at seen inRange
    unfold Disjoint at sep
    omega
  · exact Nat.mod_lt _ (by decide)

def Allowed (visible : List Span) (w : Write) :=
  fits w ∧ ∀ p ∈ visible, Disjoint w.region p

def Preserved (visible : List Span) (h k : Heap) :=
  ∀ p ∈ visible, ∀ x, Contains p x → k x = h x

theorem cleanup (xs : List Write) (visible : List Span) (h : Heap)
    (safe : ∀ w ∈ xs, Allowed visible w) :
    Preserved visible h (xs.foldl perform h) := by
  induction xs generalizing h with
  | nil => intro _ _ _ _; rfl
  | cons w xs ih =>
    obtain ⟨fit,sep⟩ := safe w (by simp)
    intro p mem x inside
    rw [List.foldl_cons,ih _ (fun y hy => safe y (by simp [hy])) p mem x inside]
    exact frame w fit p (sep p mem) h x inside

/-- A padding memset skips the status byte and ends before the payload.
    These are the two fields of the returned FP tuple in this ABI. -/
theorem padding (base : Nat) (valid : base + 24 ≤ 2^64) (h : Heap) (x : Nat)
    (outside : x = base ∨ base + 8 ≤ x) :
    perform h ⟨⟨base+1,7⟩,0,List.replicate 7 (some 0)⟩ x = h x := by
  refine frame _ ?_ ⟨x,1⟩ ?_ h x ?_
  · simp [fits]; omega
  · simp [Disjoint]; omega
  · simp [Contains]

#print axioms member
#print axioms frameBytes
#print axioms frame
#print axioms cleanup
#print axioms padding
end NiuePay.SemanticsPending
