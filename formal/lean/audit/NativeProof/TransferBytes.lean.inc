import TableABI

/-!
A byte map indexed by physical address. The copied source is read from
the old map, so even overlapping transfers see a single snapshot.
Caller proofs provide the live extents of both ranges. Neither reading
nor writing a zero-length interval requires a byte at its endpoint.
-/
namespace NativeProof.TransferBytes
open TableABI (Raw word little)

abbrev Memory := Nat → Option UInt8

def Known (h : Memory) (p : Nat) (data : Raw) : Prop :=
  ∀ i, i < data.length → h (p + i) = data[i]?

def bytes (xs : List Nat) : Raw := xs.flatMap (word 24)

def Holds (h : Memory) (p : Nat) (xs : List Nat) := Known h p (bytes xs)

def move (h : Memory) (dst src n : Nat) : Memory :=
  fun p => if dst ≤ p ∧ p < dst+n then h (src + (p - dst)) else h p

def place (h : Memory) (dst : Nat) (data : Raw) : Memory :=
  fun p => if dst ≤ p ∧ p < dst+data.length then data[p - dst]? else h p

def write (h : Memory) (dst : Nat) (xs : List Nat) := place h dst (bytes xs)

def Outside (h after : Memory) (dst n : Nat) : Prop :=
  ∀ p, p < dst ∨ dst+n ≤ p → after p = h p

structure Written (h : Memory) (dst n : Nat) (ys : List Nat) : Prop where
  width : n = ys.length * 24
  installed : Holds (write h dst ys) dst ys
  frame : Outside h (write h dst ys) dst n

structure Copied (h : Memory) (dst src n : Nat) (ys : List Nat) : Prop where
  width : n = ys.length * 24
  installed : Holds (move h dst src n) dst ys
  snapshot : ∀ j, j < n → move h dst src n (dst+j) = h (src+j)
  frame : Outside h (move h dst src n) dst n
  asWrite : move h dst src n = write h dst ys

variable {h : Memory} {dst src n : Nat} {xs ys : List Nat} {data : Raw}

private theorem width (k x : Nat) : (word k x).length = k := by
  induction k generalizing x <;> simp [word, *]

theorem size (xs : List Nat) : (bytes xs).length = xs.length * 24 := by
  unfold bytes
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, width, ih, List.length_cons]
    omega

theorem saved (h : Memory) (dst src n : Nat) (j : Nat) (inside : j < n) :
    move h dst src n (dst+j) = h (src+j) := by
  rw [move, if_pos (by omega), Nat.add_sub_cancel_left]

theorem frame (h : Memory) (dst src n : Nat) : Outside h (move h dst src n) dst n := by
  intro p other
  exact if_neg (by omega)

theorem zero (h : Memory) (dst src : Nat) :
    move h dst src 0 = h ∧ write h dst [] = h := by
  constructor
  · funext p
    exact frame h dst src 0 p (by omega)
  · funext p
    simp [write, bytes, place]
    omega

theorem installed (h : Memory) (dst : Nat) (data : Raw) :
    Known (place h dst data) dst data ∧ Outside h (place h dst data) dst data.length := by
  constructor
  · intro j inside
    rw [place, if_pos (by omega), Nat.add_sub_cancel_left]
  · intro p other
    exact if_neg (by omega)

theorem snapshot (before : Known h src data) (count : n = data.length) (dst : Nat) :
    move h dst src n = place h dst data := by
  subst n
  funext p
  by_cases inside : dst ≤ p ∧ p < dst + data.length
  · rw [move, if_pos inside, place, if_pos inside]
    exact before _ (by omega)
  · rw [move, if_neg inside, place, if_neg inside]

theorem store (count : n = xs.length * 24) (same : ys = xs) : Written h dst n ys := by
  subst ys
  have both := installed h dst (bytes xs)
  rw [size] at both
  exact ⟨count, both.1, count.symm ▸ both.2⟩

theorem transfer (captured : Holds h src xs) (count : n = xs.length * 24) (same : ys = xs) :
    Copied h dst src n ys := by
  subst ys
  have asWrite : move h dst src n = write h dst xs :=
    snapshot captured (count.trans (size xs).symm) dst
  refine ⟨count, ?_, saved h dst src n, frame h dst src n, asWrite⟩
  rw [asWrite]
  exact (store count rfl).installed

-- A disjoint copy additionally keeps the original source intact.
theorem disjoint (captured : Holds h src xs) (count : n = xs.length * 24)
    (apart : dst+n ≤ src ∨ src+n ≤ dst) : Holds (move h dst src n) src xs := by
  intro j inside
  have bound : j < n := by rwa [count, ← size]
  exact (frame h dst src n _ (by omega)).trans (captured j inside)

-- A descriptor is restored exactly when the input integer fits the
-- original 24 bytes. Extra high bits must never count as evidence.
theorem descriptor {i x : Nat} (present : xs[i]? = some x) (fits : x < 256^24) :
    little (((bytes xs).drop (i*24)).take 24) = x := by
  induction xs generalizing i with
  | nil => simp at present
  | cons y ys ih =>
    have first : bytes (y :: ys) = word 24 y ++ bytes ys := List.flatMap_cons
    rw [first]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at present
      rw [present, Nat.zero_mul, List.drop_zero, List.take_left' (width 24 x),
        TableABI.roundtrip _ _ fits]
    | succ i =>
      rw [List.getElem?_cons_succ] at present
      rw [show (i+1)*24 = (word 24 y).length + i*24 by rw [width]; omega,
        ← List.drop_drop, List.drop_left]
      exact ih present

private def exampleBytes : Memory
  | 8 => some 1
  | 9 => some 2
  | 10 => some 3
  | _ => none

theorem controls :
    move exampleBytes 9 8 2 10 = some 2 ∧
    move (move exampleBytes 9 8 1) 10 9 1 10 = some 1 ∧
    move exampleBytes 8 9 2 8 = some 2 ∧
    move exampleBytes 8 9 2 10 = some 3 ∧
    move exampleBytes 8 11 0 8 = some 1 ∧
    write exampleBytes 9 [2^184] 32 = some 1 ∧
    write exampleBytes 9 [2^184] 33 = none := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``size
  checkNativeProofAxioms ``saved
  checkNativeProofAxioms ``frame
  checkNativeProofAxioms ``zero
  checkNativeProofAxioms ``installed
  checkNativeProofAxioms ``snapshot
  checkNativeProofAxioms ``store
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``disjoint
  checkNativeProofAxioms ``descriptor
  checkNativeProofAxioms ``controls

end NativeProof.TransferBytes
