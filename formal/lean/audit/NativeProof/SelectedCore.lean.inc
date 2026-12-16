import HistoryTable

/-!
Run the bucket updates at their actual local numbers. Register zero is
the exclusive loan. An owned vector or pair must move exactly once.
Indexing a bucket requires the index returned by BoundsCheck, while
VecRemove checks its own input index. Both accesses can fault.
-/
namespace NativeProof.SelectedCore
open GetAllocation (Bytes)
open SearchRead (Chain)

abbrev Entry := Bytes × Bytes

inductive Value where
  | index (i : Nat)
  | checked (i : Nat)
  | vector (v : Bytes)
  | entry (e : Entry)

inductive Operand where
  | move (i : Nat)
  | copy (i : Nat)
  | zero

abbrev Slots := List (Nat × Value)

def take (i : Nat) : Slots → Option (Value × Slots)
  | [] => none
  | (j, x) :: xs =>
    if i = j then some (x, xs)
    else (take i xs).map fun (y, rest) => (y, (j, x) :: rest)

def read (s : Slots) : Operand → Option (Value × Slots)
  | .move i => take i s
  | .copy i => do
    let some (.index n) := s.lookup i | failure
    return (.index n, s)
  | .zero => some (.index 0, s)

def put (s : Slots) (i : Nat) (x : Value) : Option Slots :=
  if i = 0 ∨ (s.lookup i).isSome then none else some ((i, x) :: s)

def owned : Value → Bool
  | .vector _ | .entry _ => true
  | _ => false

variable {α : Type}
abbrev Next (α : Type) := α → Slots → Option (α × Value)
abbrev Step (α : Type) := Next α → Next α

def block (steps : List (Step α)) : Next α := steps.foldr (fun step next => step next) (fun _ _ => none)

def assign (dst : Nat) (op : Operand) : Step α := fun next loan s => do
  let (x, s) ← read s op
  next loan (← put s dst x)

def exit (op : Operand) : Step α := fun _ loan s => do
  let (x, s) ← read s op
  if s.any (fun reg => owned reg.2) then failure
  else return (loan, x)

-- set_value borrows the second field and returns its displaced vector.
def swap (dst : Nat) (op : Operand) : Step Entry := fun next e s => do
  let (.vector data, s) ← read s op | failure
  next (e.1, data) (← put s dst (.vector e.2))

def setBody : List (Step Entry) :=
@set@

def setWith (ops : List (Step Entry)) (e : Entry) (v : Bytes) : Option (Entry × Bytes) := do
  let (changed, .vector old) ← block ops e [(1, .vector v)] | failure
  return (changed, old)

theorem set_eq (e : Entry) (v : Bytes) :
    setWith setBody e v = some ((e.1, v), e.2) := by rfl

def bounds (dst : Nat) (op : Operand) : Step Chain := fun next xs s => do
  let (.index i, s) ← read s op | failure
  let _ ← xs[i]?
  next xs (← put s dst (.checked i))

def setAt (helper : List (Step Entry)) (dst checked : Nat) (op : Operand) : Step Chain :=
    fun next xs s => do
  let some (.checked i) := s.lookup checked | failure
  let (.vector payload, s) ← read s op | failure
  let e ← xs[i]?
  let (changed, old) ← setWith helper e payload
  next (xs.set i changed) (← put s dst (.vector old))

def removeAt (dst : Nat) (op : Operand) : Step Chain := fun next xs s => do
  let (.index i, s) ← read s op | failure
  let e ← xs[i]?
  next (xs.eraseIdx i) (← put s dst (.entry e))

def replaceBody : List (Step Chain) :=
@replace@

def eraseBody : List (Step Chain) :=
@erase@

def replaceWith (ops : List (Step Chain)) (xs : Chain) (i : Nat) (v : Bytes) :
    Option (Chain × Bytes) := do
  let (ys, .vector old) ← block ops xs [(1, .index i), (2, .vector v)] | failure
  return (ys, old)

def eraseWith (ops : List (Step Chain)) (xs : Chain) (i : Nat) : Option (Chain × Entry) := do
  let (ys, .entry old) ← block ops xs [(1, .index i)] | failure
  return (ys, old)

def replace (xs : Chain) (i : Nat) (v : Bytes) : Option (Chain × Bytes) :=
  replaceWith replaceBody xs i v

def erase (xs : Chain) (i : Nat) : Option (Chain × Entry) := eraseWith eraseBody xs i

private theorem reached (xs : Chain) (i : Nat) (v : Bytes) :
    block replaceBody xs [(1, .index i), (2, .vector v)] = do
      let _ ← xs[i]?
      let e ← xs[i]?
      let (changed, old) ← setWith setBody e v
      return (xs.set i changed, .vector old) := by rfl

theorem replace_eq (xs : Chain) (i : Nat) (v : Bytes) :
    replace xs i v = xs[i]?.map (fun e => (xs.modify i (fun old => (old.1, v)), e.2)) := by
  rw [replace, replaceWith, reached]
  cases h : xs[i]? with
  | none => rfl
  | some e => simp [set_eq, List.modify_eq_set, h]

private theorem removed (xs : Chain) (i : Nat) :
    block eraseBody xs [(1, .index i)] = do
      let e ← xs[i]?
      return (xs.eraseIdx i, .entry e) := by rfl

theorem erase_eq (xs : Chain) (i : Nat) :
    erase xs i = xs[i]?.map (fun e => (xs.eraseIdx i, e)) := by
  rw [erase, eraseWith, removed]
  cases xs[i]? <;> rfl

theorem outOfRange (xs : Chain) (i : Nat) (v : Bytes) (past : xs.length ≤ i) :
    replace xs i v = none ∧ erase xs i = none := by
  simp [replace_eq, erase_eq, List.getElem?_eq_none past]

private def copyInput : List (Step Entry) :=
@copyInput@
private def useMoved : List (Step Entry) :=
@useMoved@
private def noBounds : List (Step Chain) :=
@noBounds@
private def firstOnly : List (Step Chain) :=
@first@
private def copyPair : List (Step Chain) :=
@copyPair@
private def eraseFirst : List (Step Chain) :=
@eraseFirst@

theorem changedOwnership (e : Entry) (v : Bytes) :
    setWith copyInput e v = none ∧ setWith useMoved e v = none := by
  exact ⟨rfl, rfl⟩

-- Both keys hash to bucket 1. Selecting the first slot instead of the
-- matched one returns different data and changes a different entry.
private def collision : Chain := [([1], [3]), ([5], [7])]

theorem collisionSite :
    SearchRead.bucket [1] = 1 ∧ SearchRead.bucket [5] = 1 ∧
    SearchRead.find collision [5] = some 1 := by decide +kernel

theorem changedReplacement :
    replace collision 1 [9] = some ([([1], [3]), ([5], [9])], [7]) ∧
    replaceWith noBounds collision 1 [9] = none ∧
    replaceWith firstOnly collision 1 [9] = some ([([1], [9]), ([5], [7])], [3]) := by
  decide +kernel

theorem changedRemoval :
    erase collision 1 = some ([([1], [3])], ([5], [7])) ∧
    eraseWith copyPair collision 1 = none ∧
    eraseWith eraseFirst collision 1 = some ([([5], [7])], ([1], [3])) := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``set_eq
  checkNativeProofAxioms ``replace_eq
  checkNativeProofAxioms ``erase_eq
  checkNativeProofAxioms ``outOfRange
  checkNativeProofAxioms ``changedOwnership
  checkNativeProofAxioms ``collisionSite
  checkNativeProofAxioms ``changedReplacement
  checkNativeProofAxioms ``changedRemoval

end NativeProof.SelectedCore
