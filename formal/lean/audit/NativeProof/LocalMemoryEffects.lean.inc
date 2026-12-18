import TransferBytes

/-!
Effects of transfer_copy and lookup_compare on the application's byte map.
Caller obligations include valid pointer provenance, live readable/writable
extents and no address overflow. A missing byte means unavailable evidence.
The model assigns no C result to undefined calls. The observer's own storage
is separate. Its environmental checks and output may fail before or after
the library operation. A late failure never rolls back an executed operation.
-/
namespace NativeProof.LocalMemoryEffects
open TableABI (Raw)
open TransferBytes (Memory Known Outside move place)

inductive Record where
  | transfer (kind dst src width : Nat) (before after : Raw)
  | comparison (left right width code : Nat)
  deriving DecidableEq

inductive Run (α : Type) where
  | blocked
  | invalid
  | stopped (heap : Memory) (result : α)
  | done (heap : Memory) (result : α) (record : Record)

def Run.effect {α : Type} : Run α → Option (Memory × α)
  | .blocked | .invalid => none
  | .stopped h v | .done h v _ => some (h,v)

def Run.observation {α : Type} : Run α → Option Record
  | .done _ _ r => some r
  | _ => none

def read (h : Memory) (p : Nat) : Nat → Option Raw
  | 0 => some []
  | n+1 =>
    match h p, read h (p+1) n with
    | some x, some xs => some (x :: xs)
    | _, _ => none

variable {h : Memory} {p dst src n : Nat} {xs : Raw}

theorem read_known (ok : Known h p xs) : read h p xs.length = some xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have head : h p = some x := by simpa using ok 0 (by simp)
    have tail : Known h (p+1) xs := by
      intro i hi
      rw [show p+1+i = p+(i+1) by omega]
      simpa using ok (i+1) (by simpa using hi)
    simp [read, head, ih tail]

theorem read_bytes (ok : read h p n = some xs) : n = xs.length ∧ Known h p xs := by
  induction n generalizing p xs with
  | zero =>
    simp [read] at ok
    subst xs
    simp [Known]
  | succ n ih =>
    cases head : h p with
    | none => simp [read, head] at ok
    | some x =>
      cases rest : read h (p+1) n with
      | none => simp [read, head, rest] at ok
      | some tail =>
        simp [read, head, rest] at ok
        subst xs
        obtain ⟨width, bytes⟩ := ih rest
        refine ⟨by simp [width], ?_⟩
        intro i hi
        cases i with
        | zero => simpa using head
        | succ j =>
          rw [show p+(j+1) = p+1+j by omega, List.getElem?_cons_succ]
          exact bytes j (by simpa using hi)

-- The bytewise update agrees with a temporary array even when the ranges
-- overlap. The observer must reread the destination after the move.
theorem copied (dst : Nat) (got : read h src n = some xs) :
    move h dst src n = place h dst xs ∧
    read (move h dst src n) dst n = some xs ∧
    Outside h (move h dst src n) dst n := by
  obtain ⟨width, bytes⟩ := read_bytes got
  have same := TransferBytes.snapshot bytes width dst
  refine ⟨same, ?_, TransferBytes.frame h dst src n⟩
  rw [same, width]
  exact read_known (TransferBytes.installed h dst xs).1

def supported (kind dst src n : Nat) : Bool :=
  decide (dst ≠ 0 ∧ src ≠ 0 ∧ (kind = 4 ∨
    (kind = 0 ∧ (dst+n ≤ src ∨ src+n ≤ dst))))

def beginAllowed (src n : Nat) (beginOK : Bool) : Bool :=
  beginOK && decide (src ≠ 0 ∧ n ≤ 48 * 8)

-- Reference library contract, with a temporary array taken from the old map.
def rawCopy (h : Memory) (kind dst src n : Nat) : Option (Memory × Nat) :=
  if supported kind dst src n then (read h src n).map fun data => (place h dst data, dst)
  else none

def transferCopy (h : Memory) (kind dst src n : Nat) (beginOK endOK : Bool) : Run Nat :=
  if beginAllowed src n beginOK then
    match read h src n with
    | none => .invalid
    | some input =>
      if supported kind dst src n then
        let after := move h dst src n
        if endOK then
          match read after dst n with
          | some output => .done after dst (.transfer kind dst src n input output)
          | none => .stopped after dst
        else .stopped after dst
      else .invalid
  else .blocked

theorem transfer_paths {kind : Nat} {beginOK : Bool} (endOK : Bool)
    (entered : beginAllowed src n beginOK = true)
    (legal : supported kind dst src n = true) (got : read h src n = some xs) :
    transferCopy h kind dst src n beginOK endOK =
      if endOK then .done (place h dst xs) dst (.transfer kind dst src n xs xs)
      else .stopped (place h dst xs) dst := by
  obtain ⟨same, received, _⟩ := copied dst got
  rw [same] at received
  rw [transferCopy, if_pos entered, got]
  simp only [legal, ↓reduceIte, received, same]

theorem transfer_effect (h : Memory) (kind dst src n : Nat) (beginOK endOK : Bool) :
    (transferCopy h kind dst src n beginOK endOK).effect =
      if beginAllowed src n beginOK then rawCopy h kind dst src n else none := by
  cases entered : beginAllowed src n beginOK with
  | false => simp [transferCopy, entered, Run.effect]
  | true =>
    cases got : read h src n with
    | none =>
      cases legal : supported kind dst src n <;>
        simp [rawCopy, transferCopy, entered, got, legal, Run.effect]
    | some data =>
      cases legal : supported kind dst src n with
      | false => simp [rawCopy, transferCopy, entered, got, legal, Run.effect]
      | true =>
        rw [transfer_paths endOK entered legal got]
        cases endOK <;> simp [rawCopy, got, legal, Run.effect]

theorem memcpy_source (legal : supported 0 dst src n = true) (got : read h src n = some xs) :
    read (move h dst src n) src n = some xs := by
  simp [supported] at legal
  obtain ⟨width, bytes⟩ := read_bytes got
  rw [width]
  apply read_known
  intro i inside
  exact (TransferBytes.frame h dst src xs.length _ (by omega)).trans (bytes i inside)

theorem empty_copy (h : Memory) {kind dst src : Nat} (legal : supported kind dst src 0 = true) :
    transferCopy h kind dst src 0 true true =
      .done h dst (.transfer kind dst src 0 [] []) := by
  have start : beginAllowed src 0 true = true := by
    simp [supported] at legal
    simp [beginAllowed, legal.2.1]
  rw [transferCopy, if_pos start, read]
  simp [legal, (TransferBytes.zero h dst src).1, read]

-- memcmp can return any integer with the specified sign on a mismatch.
-- Keep that integer all the way to the caller, even though the file uses
-- only 1 (different) and 2 (equal). The two read ranges may alias.
def bytesCompare (delta : UInt8 → UInt8 → Int) : Raw → Raw → Int
  | [], [] => 0
  | [], _::_ => -1
  | _::_, [] => 1
  | x::xs, y::ys => if x = y then bytesCompare delta xs ys else delta x y

theorem comparison_zero (delta : UInt8 → UInt8 → Int)
    (nonzero : ∀ x y, x ≠ y → delta x y ≠ 0) (xs ys : Raw) :
    bytesCompare delta xs ys = 0 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [bytesCompare]
  | cons x xs ih =>
    cases ys with
    | nil => simp [bytesCompare]
    | cons y ys =>
      by_cases same : x = y
      · subst y
        simp [bytesCompare, ih]
      · simp [bytesCompare, same, nonzero x y same]

def savedCompare (xs ys : Option Raw) (delta : UInt8 → UInt8 → Int) : Option Int :=
  match xs, ys with
  | some a, some b => some (bytesCompare delta a b)
  | _, _ => none

def rawCompare (h : Memory) (left right n : Nat) (delta : UInt8 → UInt8 → Int) :
    Option (Memory × Int) :=
  (savedCompare (read h left n) (read h right n) delta).map fun result => (h,result)

-- Address-based formulation. Account for the entire readable extent,
-- choosing the first difference in address order. This imposes no order
-- on the physical loads performed inside libc.
def compareAt (h : Memory) (left right : Nat) (delta : UInt8 → UInt8 → Int) : Nat → Option Int
  | 0 => some 0
  | n+1 =>
    match h left, h right, compareAt h (left+1) (right+1) delta n with
    | some x, some y, some rest => some (if x = y then rest else delta x y)
    | _, _, _ => none

theorem compare_reads (h : Memory) (left right n : Nat) (delta : UInt8 → UInt8 → Int) :
    compareAt h left right delta n =
      savedCompare (read h left n) (read h right n) delta := by
  induction n generalizing left right with
  | zero => rfl
  | succ n ih =>
    rw [compareAt, ih, read, read]
    cases h left <;> cases h right <;> cases read h (left+1) n <;>
      cases read h (right+1) n <;> rfl

def compareAllowed (left right n : Nat) : Bool :=
  decide (left ≠ 0 ∧ right ≠ 0 ∧ n ≠ 0 ∧ n ≤ 8)

def lookupCompare (h : Memory) (left right n : Nat) (delta : UInt8 → UInt8 → Int)
    (endOK : Bool) : Run Int :=
  if compareAllowed left right n then
    match compareAt h left right delta n with
    | none => .invalid
    | some result =>
      if endOK then .done h result (.comparison left right n (if result = 0 then 2 else 1))
      else .stopped h result
  else .blocked

theorem compare_effect (h : Memory) (left right n : Nat) (delta : UInt8 → UInt8 → Int)
    (endOK : Bool) :
    (lookupCompare h left right n delta endOK).effect =
      if compareAllowed left right n then rawCompare h left right n delta else none := by
  rw [lookupCompare, compare_reads, rawCompare]
  cases compareAllowed left right n <;>
    cases savedCompare (read h left n) (read h right n) delta <;> cases endOK <;> rfl

theorem compare_paths {left right : Nat} {ys : Raw} (delta : UInt8 → UInt8 → Int)
    (endOK : Bool) (entered : compareAllowed left right n = true)
    (l : read h left n = some xs) (r : read h right n = some ys) :
    lookupCompare h left right n delta endOK =
      let result := bytesCompare delta xs ys
      if endOK then .done h result (.comparison left right n (if result = 0 then 2 else 1))
      else .stopped h result := by
  rw [lookupCompare, if_pos entered, compare_reads, l, r]
  rfl

-- The actual caller short-circuits on equal zero lengths. The raw library
-- answer is zero, but a direct call to the observer would fail its guard.
theorem empty_compare (h : Memory) (left right : Nat) (delta : UInt8 → UInt8 → Int)
    (endOK : Bool) :
    rawCompare h left right 0 delta = some (h,0) ∧
    lookupCompare h left right 0 delta endOK = .blocked := by
  refine ⟨rfl, ?_⟩
  simp [lookupCompare, compareAllowed]

private def exampleMap : Memory
  | 8 => some 1
  | 9 => some 2
  | 10 => some 3
  | _ => none

private def unequal (x y : UInt8) : Int := if x < y then -7 else 9

theorem controls :
    (transferCopy exampleMap 4 9 8 2 true true).observation =
      some (.transfer 4 9 8 2 [1,2] [1,2]) ∧
    (transferCopy exampleMap 0 9 8 2 true true).effect.isNone = true ∧
    (transferCopy exampleMap 4 9 8 2 false true).effect.isNone = true ∧
    ((transferCopy exampleMap 4 9 8 2 true false).effect.bind fun e => e.1 10) = some 2 ∧
    (transferCopy exampleMap 4 9 8 2 true false).observation = none ∧
    (transferCopy exampleMap 0 11 11 0 true true).observation =
      some (.transfer 0 11 11 0 [] []) ∧
    (lookupCompare exampleMap 8 9 2 unequal true).effect.map Prod.snd = some (-7) ∧
    (lookupCompare exampleMap 9 8 2 unequal false).effect.map Prod.snd = some 9 ∧
    (lookupCompare exampleMap 9 8 2 unequal false).observation = none ∧
    (lookupCompare exampleMap 8 8 3 unequal true).observation = some (.comparison 8 8 3 2) ∧
    (lookupCompare exampleMap 8 9 3 unequal true).effect.isNone = true := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``read_known
  checkNativeProofAxioms ``read_bytes
  checkNativeProofAxioms ``copied
  checkNativeProofAxioms ``transfer_paths
  checkNativeProofAxioms ``transfer_effect
  checkNativeProofAxioms ``memcpy_source
  checkNativeProofAxioms ``empty_copy
  checkNativeProofAxioms ``comparison_zero
  checkNativeProofAxioms ``compare_reads
  checkNativeProofAxioms ``compare_paths
  checkNativeProofAxioms ``compare_effect
  checkNativeProofAxioms ``empty_compare
  checkNativeProofAxioms ``controls

end NativeProof.LocalMemoryEffects
