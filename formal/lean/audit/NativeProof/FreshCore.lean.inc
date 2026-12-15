import HistoryRun

/-!
A direct interpretation of the two new functions. Each projected local
owns its value until one move consumes it. The four fresh buckets are
individually observable through the supplier argument, even though the
actual VecNew operation returns the same empty contents each time.
-/
namespace NativeProof.FreshCore
open SearchRead (Chain)
open HistoryTable (TableState initial)
open HistoryRun (State Stack start)

abbrev Cell := Chain × Nat
abbrev Supply := Nat → Cell

def columns (a b c d : Cell) : TableState :=
  ⟨fun i => if i = 0 then a.1 else if i = 1 then b.1 else if i = 2 then c.1 else d.1,
   fun i => if i = 0 then a.2 else if i = 1 then b.2 else if i = 2 then c.2 else d.2⟩

inductive Value where
  | cell (v : Cell)
  | array (a b c d : Cell)
  | table (t : TableState)
  | stack (s : Stack)
  | fields (t : TableState) (s : Stack)
  | store (s : State)

inductive Operand where
  | move (i : Nat)
  | copy (i : Nat)

abbrev Slots := List (Nat × Value)
abbrev Next := Slots → Option Value
abbrev Step := Next → Next

def take (i : Nat) : Slots → Option (Value × Slots)
  | [] => none
  | (j, v) :: xs =>
    if i = j then some (v, xs)
    else (take i xs).map fun (x, rest) => (x, (j, v) :: rest)

def read (s : Slots) : Operand → Option (Value × Slots)
  | .move i => take i s
  | .copy _ => none

def put (next : Next) (s : Slots) (dst : Nat) (v : Value) :=
  if (s.lookup dst).isSome then none else next ((dst, v) :: s)

def block (steps : List Step) : Option Value :=
  steps.foldr (fun step next => step next) (fun _ => none) []

def exit (op : Operand) : Step := fun _ s => do
  let (v, []) ← read s op | failure
  return v

def fresh (make : Supply) (dst : Nat) : Step := fun next s =>
  put next s dst (.cell (make dst))

def array4 (dst : Nat) (a b c d : Operand) : Step := fun next s => do
  let (.cell x, s) ← read s a | failure
  let (.cell y, s) ← read s b | failure
  let (.cell z, s) ← read s c | failure
  let (.cell w, s) ← read s d | failure
  put next s dst (.array x y z w)

def wrapTable (dst : Nat) (op : Operand) : Step := fun next s => do
  let (.array a b c d, s) ← read s op | failure
  put next s dst (.table (columns a b c d))

def invoke (result : Option TableState) (dst : Nat) : Step := fun next s => do
  let t ← result
  put next s dst (.table t)

def emptyStack (dst : Nat) : Step := fun next s => put next s dst (.stack [])

def wrapStore (dst : Nat) (data history : Operand) : Step := fun next s => do
  let (.table t, s) ← read s data | failure
  let (.stack xs, s) ← read s history | failure
  put next s dst (.fields t xs)

def refineStore (dst : Nat) (op : Operand) : Step := fun next s => do
  let (.fields t xs, s) ← read s op | failure
  put next s dst (.store ⟨t, xs⟩)

def tableBody (make : Supply) : List Step :=
@table@

def storeBody (result : Option TableState) : List Step :=
@store@

def asTable (steps : List Step) : Option TableState := do
  let .table t ← block steps | failure
  return t

def asStore (steps : List Step) : Option State := do
  let .store s ← block steps | failure
  return s

-- The symbolic supplier distinguishes a permutation of the moves even
-- when every physical bucket starts with length and capacity zero.
theorem positions (make : Supply) :
    asTable (tableBody make) = some (columns (make 0) (make 1) (make 2) (make 3)) := by rfl

theorem wrapped (result : Option TableState) :
    asStore (storeBody result) = result.map (fun t => ⟨t, []⟩) := by
  cases result <;> rfl

def table := asTable (tableBody (fun _ => ([], 0)))
def store := asStore (storeBody table)

theorem table_eq : table = some initial := by
  rw [table, positions]
  simp [columns, initial]
  rfl

theorem store_eq : store = some start := by
  rw [store, wrapped, table_eq]
  rfl

private def missing (make : Supply) : List Step :=
@missing@
private def copied (make : Supply) : List Step :=
@copied@
private def duplicate (make : Supply) : List Step :=
@duplicate@
private def reordered (make : Supply) : List Step :=
@reordered@
private def missingHistory (result : Option TableState) : List Step :=
@missingHistory@
private def lostCoerce (result : Option TableState) : List Step :=
@lostCoerce@
private def copiedStore (result : Option TableState) : List Step :=
@copiedStore@

theorem changedTable (make : Supply) :
    asTable (missing make) = none ∧ asTable (copied make) = none ∧
      asTable (duplicate make) = none := by exact ⟨rfl, rfl, rfl⟩

theorem changedOrder :
    let make : Supply := fun i => ([], i)
    (asTable (tableBody make)).map (fun t => t.capacity 0) = some 0 ∧
    (asTable (reordered make)).map (fun t => t.capacity 0) = some 3 := by
  exact ⟨rfl, rfl⟩

theorem changedStore (t : TableState) :
    asStore (missingHistory (some t)) = none ∧ asStore (lostCoerce (some t)) = none ∧
      asStore (copiedStore (some t)) = none := by exact ⟨rfl, rfl, rfl⟩

run_cmd do
  checkNativeProofAxioms ``positions
  checkNativeProofAxioms ``wrapped
  checkNativeProofAxioms ``table_eq
  checkNativeProofAxioms ``store_eq
  checkNativeProofAxioms ``changedTable
  checkNativeProofAxioms ``changedOrder
  checkNativeProofAxioms ``changedStore

end NativeProof.FreshCore
