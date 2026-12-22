import SemanticsPointers
import IntegratedShiftCall

/- LP64 projections of the sequential primitives. Numbers denote GMP
   magnitudes and indices into a memory map denote live object addresses. -/
namespace NiuePay.SemanticsBits
open IntegratedShiftCall SemanticsPointers
set_option autoImplicit false

abbrev Memory := Nat → Nat

def concat (h : Memory) (dst left right width : Nat) : Memory :=
  let mid := replace h dst (h left <<< width)
  replace mid dst (mid dst ||| mid right)

theorem concatenate {m n : Nat} (x : BitVec m) (y : BitVec n) (h : Memory)
    (d l r : Nat) (hx : h l = x.toNat) (hy : h r = y.toNat) (sep : r ≠ d) :
    concat h d l r n d = (x ++ y).toNat ∧ ∀ i, i ≠ d → concat h d l r n i = h i := by
  simp [concat,replace,sep,hx,hy]
  intro i diff
  simp [diff]

theorem appendChunk {m : Nat} (x : BitVec m) (chunk : BitVec 64) (h : Memory)
    (d : Nat) (hx : h d = x.toNat) :
    let tmp := replace h d (h d <<< 64)
    let out := replace tmp d (tmp d + chunk.toNat)
    out d = (x ++ chunk).toNat ∧ ∀ i, i ≠ d → out i = h i := by
  simp [replace,hx,Nat.shiftLeft_add_eq_or_of_lt chunk.isLt]
  intro i diff
  simp [diff]

/-- Connect the distinct descriptor invariant to the arithmetic shift
    even when the amount exceeds the length. -/
theorem arithmetic (h : Table) (live : History h) (i j src dst : Nat)
    (input : h i = some src) (output : h j = some dst) (apart : i ≠ j)
    (mem : Memory) (w shift : Nat) (fit : shift < 2^64) (form : mem src < 2^w) :
    shiftInto mem dst src w shift dst =
      ((BitVec.ofNat w (mem src)).sshiftRight shift).toNat ∧
    ∀ a, a ≠ dst → shiftInto mem dst src w shift a = mem a :=
  shiftMemory mem dst src w shift (separated live input output apart) form fit

abbrev Bits := Nat → Bool
abbrev Bank := Nat → Bits

def update (h : Bank) (d i : Nat) (b : Bool) : Bank :=
  fun p j => if p = d ∧ j = i then b else h p j

def copy (h : Bank) (d x : Nat) : Bank := fun p => if p = d then h x else h p

def loop (d lo src : Nat) : Nat → Bank → Bank
  | 0,h => h
  | n+1,h =>
    let mid := loop d lo src n h
    update mid d (lo+n) (mid src n)

theorem untouched (d lo src n : Nat) (h : Bank) (p : Nat) (ne : p ≠ d) :
    loop d lo src n h p = h p := by
  induction n with
  | zero => rfl
  | succ n ih => funext j; simp [loop,update,ne,ih]

theorem sliceLoop (d lo src n : Nat) (h : Bank) (sep : src ≠ d) (j : Nat) :
    loop d lo src n h d j = if lo ≤ j ∧ j < lo+n then h src (j-lo) else h d j := by
  induction n with
  | zero => simp [loop,show ¬(lo ≤ j ∧ j < lo) by omega]
  | succ n ih =>
    simp only [loop,update,true_and,untouched d lo src n h src sep,ih]
    by_cases eq : j = lo+n
    · simp [eq]
    · rw [if_neg eq]
      simp [show (lo ≤ j ∧ j < lo+(n+1)) ↔ (lo ≤ j ∧ j < lo+n) by omega]

/-- The destination can alias the original word. The slice must remain
    stable after the initial copy and each subsequent bit write. -/
theorem slice (h : Bank) (d x src lo n : Nat) (sep : src ≠ d) :
    let out := loop d lo src n (copy h d x)
    (∀ j, out d j = if lo ≤ j ∧ j < lo+n then h src (j-lo) else h x j) ∧
    ∀ p, p ≠ d → out p = h p := by
  constructor
  · intro j
    simp [sliceLoop _ _ _ _ _ sep,copy,sep]
  · intro p ne
    simp [untouched _ _ _ _ _ p ne,copy,ne]

theorem single (h : Bank) (d x i : Nat) (b : Bool) :
    let out := update (copy h d x) d i b
    (∀ j, out d j = if j = i then b else h x j) ∧
    ∀ p, p ≠ d → out p = h p := by
  constructor
  · intro j
    simp [update,copy]
  · intro p ne
    funext j
    simp [update,copy,ne]

theorem loopRange (start n w i : Nat) (fit : w < 2^64) (within : start+n ≤ w) (step : i < n) :
    start+i < w ∧ (start+i)%2^64 = start+i ∧ (i+1)%2^64 = i+1 := by
  exact ⟨by omega,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

#print axioms concatenate
#print axioms appendChunk
#print axioms arithmetic
#print axioms untouched
#print axioms sliceLoop
#print axioms slice
#print axioms single
#print axioms loopRange
end NiuePay.SemanticsBits
