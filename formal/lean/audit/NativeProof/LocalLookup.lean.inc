import PlainDecision

/-!
The direct caller hashes the query, then walks the selected chain until
the first match. Project the unsigned slot, the cursor at loop exit,
and all reached probes, including keys that skip the library comparison.
The scan has no input for a predicted hit, cursor or reply.
-/
namespace NativeProof.LocalLookup
open GetAllocation (Bytes)
open SearchRead (Chain)

abbrev HashStep := Nat × Nat
abbrev Candidate := Nat × List Nat × Nat

def hashLoop (slot : Nat) : Bytes → Nat × List HashStep
  | [] => (slot, [])
  | b :: tail =>
    let next := (3 * slot + b.toNat) % 4
    let rest := hashLoop next tail
    (rest.1, (b.toNat, next) :: rest.2)

def hash (k : Bytes) := (hashLoop 0 k).1
def hashes (k : Bytes) := (hashLoop 0 k).2

-- The caller uses only the zero test on memcmp. Record 0 for a
-- skipped call, 1 for a nonzero result and 2 for a zero result.
def comparison (a k : Bytes) : Nat :=
  if a.length ≠ k.length ∨ a.length = 0 then 0 else if a = k then 2 else 1

def breaks (stored width cmp : Nat) : Bool :=
  stored == width && (stored == 0 || cmp == 2)

def scan (k : Bytes) (i : Nat) : Chain → Nat × List Candidate
  | [] => (i, [])
  | (a, _) :: tail =>
    let cmp := comparison a k
    let rest := if breaks a.length k.length cmp then (i, []) else scan k (i+1) tail
    (rest.1, (i, a.map Int.toNat, cmp) :: rest.2)

def cursor (xs : Chain) (k : Bytes) := (scan k 0 xs).1
def candidates (xs : Chain) (k : Bytes) := (scan k 0 xs).2
def result (xs : Chain) (k : Bytes) :=
  if cursor xs k < xs.length then some (cursor xs k) else none

private theorem slot (k : Bytes) (h : Fin 4) :
    (hashLoop h.val k).1 = (k.foldl SearchRead.step h).val := by
  induction k generalizing h with
  | nil => rfl
  | cons b k ih =>
    rw [List.foldl_cons, ← ih, hashLoop]
    simp [SearchRead.step, Nat.mul_comm]

theorem hashed (k : Bytes) : hash k = (SearchRead.bucket k).val :=
  slot k 0

private theorem matchesKey (a k : Bytes) :
    breaks a.length k.length (comparison a k) = true ↔ a = k := by
  by_cases len : a.length = k.length
  · by_cases empty : a.length = 0
    · have other := len.symm.trans empty
      simp [List.eq_nil_of_length_eq_zero empty, List.eq_nil_of_length_eq_zero other, breaks]
    · simp [breaks, comparison, len, show k.length ≠ 0 by omega]
  · have diff : a ≠ k := fun eq => len (congrArg List.length eq)
    simp [breaks, len, diff]

private theorem exitAt (xs : Chain) (k : Bytes) (i : Nat) :
    (scan k i xs).1 = i + (SearchRead.find xs k).getD xs.length := by
  induction xs generalizing i with
  | nil => simp [scan, SearchRead.find]
  | cons e xs ih =>
    obtain ⟨a,v⟩ := e
    by_cases hit : a = k
    · simp [scan, SearchRead.find, SearchRead.equalIff, matchesKey, hit]
    · simp only [scan, matchesKey, if_neg hit, SearchRead.find, SearchRead.equalIff, ih,
        List.length_cons]
      cases SearchRead.find xs k <;> simp <;> omega

theorem stopped (xs : Chain) (k : Bytes) :
    cursor xs k = (SearchRead.find xs k).getD xs.length := by
  simpa [cursor] using exitAt xs k 0

theorem located (xs : Chain) (k : Bytes) :
    result xs k = SearchRead.find xs k := by
  rw [result, stopped]
  cases h : SearchRead.find xs k with
  | none => simp
  | some j =>
    obtain ⟨bound, _⟩ := SearchRead.found xs k j h
    simp [bound]

-- The generated routines use explicit narrowing. For a valid key and
-- chain the caller's unreduced sum and both incremented cursors fit.
theorem wordBounds (h b i limit : Nat) (seed : h < 4) (byte : b ≤ 255)
    (inside : i < limit) (small : limit < 2^64) :
    3*h + b ≤ 264 ∧ (3*h + b) % 2^64 = 3*h + b ∧ (i+1) % 2^64 = i+1 := by
  exact ⟨by omega, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

theorem projected (xs : Chain) (k : Bytes) (valid : PlainDecision.Valid (xs,k)) :
    SearchC.hash k = some (hash k) ∧ SearchC.locate xs k = some (result xs k) := by
  rw [hashed, located]
  exact ⟨SearchC.hashed k valid.2.2, SearchC.located xs k valid.1 valid.2.1 valid.2.2⟩

-- Replay just the decision data after binding the trace to the input
-- and stored keys. A miss needs every probe, and a hit ends the log.
def decodeHash (h : Nat) : List HashStep → Option Nat
  | [] => some h
  | (b,next) :: tail =>
    if next = (3*h + b) % 4 then decodeHash next tail else none

def legal (size width cmp : Nat) : Bool :=
  if size ≠ width ∨ size = 0 then cmp == 0 else cmp == 1 || cmp == 2

def decode (width limit i : Nat) : List Candidate → Option Nat
  | [] => if i = limit then some i else none
  | (j,a,cmp) :: tail =>
    if i = j ∧ i < limit ∧ legal a.length width cmp then
      if breaks a.length width cmp then
        if tail.isEmpty then some i else none
      else decode width limit (i+1) tail
    else none

private theorem decodeSteps (h : Nat) (k : Bytes) :
    decodeHash h (hashLoop h k).2 = some (hashLoop h k).1 := by
  induction k generalizing h with
  | nil => rfl
  | cons b k ih => simp [hashLoop, decodeHash, ih]

private theorem decodeScan (k : Bytes) (i : Nat) (xs : Chain) :
    decode k.length (i + xs.length) i (scan k i xs).2 = some (scan k i xs).1 := by
  induction xs generalizing i with
  | nil => simp [scan, decode]
  | cons e xs ih =>
    obtain ⟨a,v⟩ := e
    have room : i < i + ((a,v) :: xs).length := by simp
    have next : i + ((a,v) :: xs).length = i+1 + xs.length := by simp; omega
    have good : legal a.length k.length (comparison a k) = true := by
      unfold legal comparison
      split
      · rfl
      · split <;> rfl
    simp only [scan, decode, List.length_map, room, good, true_and, ite_true]
    cases h : breaks a.length k.length (comparison a k) with
    | false =>
      rw [next]
      exact ih (i+1)
    | true => rfl

theorem replay (xs : Chain) (k : Bytes) :
    decodeHash 0 (hashes k) = some (hash k) ∧
    decode k.length xs.length 0 (candidates xs k) = some (cursor xs k) := by
  refine ⟨decodeSteps 0 k, ?_⟩
  simpa [cursor, candidates] using decodeScan k 0 xs

theorem controls :
    decodeHash 0 [(255,3),(0,1)] = some 1 ∧ decodeHash 0 [(255,3),(0,0)] = none ∧
    decode 0 2 0 [(0,[],0)] = some 0 ∧ decode 0 2 0 [(0,[],2)] = none ∧
    decode 1 2 0 [(0,[],0),(1,[8],1)] = some 2 ∧ decode 1 2 0 [(0,[],0)] = none ∧
    decode 1 2 0 [(0,[8],2),(1,[8],2)] = none ∧ decode 1 2 0 [(1,[8],2)] = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``hashed
  checkNativeProofAxioms ``stopped
  checkNativeProofAxioms ``located
  checkNativeProofAxioms ``wordBounds
  checkNativeProofAxioms ``projected
  checkNativeProofAxioms ``replay
  checkNativeProofAxioms ``controls

end NativeProof.LocalLookup
