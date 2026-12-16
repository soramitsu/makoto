import FreshCore

/-!
C aggregate construction for the four fresh buckets and the store.
Implicit initializers set omitted integer fields to zero and omitted
pointers to null. We distinguish null from a pointer to an automatic
object which would expire at function exit. No claim about padding or
a particular bit pattern for null is needed.
-/
namespace NativeProof.FreshC
open HistoryTable (TableState initial)
open HistoryRun (State start)

inductive Address where
  | null
  | automatic
  deriving DecidableEq

structure Descriptor where
  ptr : Address
  len : Nat
  cap : Nat
  deriving DecidableEq

structure Aggregate where
  a : Descriptor
  b : Descriptor
  c : Descriptor
  d : Descriptor
  deriving DecidableEq

inductive Value where
  | vector (v : Descriptor)
  | array (a : Aggregate)
  | table (a : Aggregate)
  | link (p : Address)
  | store (a : Aggregate) (p : Address)
  deriving DecidableEq

inductive Step where
  | init (dst : Nat) (ptr : Option Address) (len cap : Option Nat)
  | array (dst a b c d : Nat)
  | pack (dst src : Nat)
  | call (dst : Nat)
  | link (dst : Nat) (ptr : Address)
  | pair (dst table history : Nat)
  | copy (dst src : Nat)
  | skip
  | exit (src : Nat)

abbrev Supply := Nat → Descriptor → Descriptor
abbrev Slots := List (Nat × Value)

-- Locals become readable only on assignment. Aggregate copies read the
-- previous descriptor by value. Sources remain readable after a copy.
def exec (make : Supply) (called : Option Aggregate) : List Step → Slots → Option Value
  | [], _ => none
  | op :: rest, s => do
    match op with
    | .init dst ptr len cap =>
      let v := make dst ⟨ptr.getD .null, len.getD 0, cap.getD 0⟩
      exec make called rest ((dst, .vector v) :: s)
    | .array dst i j k l =>
      let some (.vector a) := s.lookup i | failure
      let some (.vector b) := s.lookup j | failure
      let some (.vector c) := s.lookup k | failure
      let some (.vector d) := s.lookup l | failure
      exec make called rest ((dst, .array ⟨a, b, c, d⟩) :: s)
    | .pack dst src =>
      let some (.array a) := s.lookup src | failure
      exec make called rest ((dst, .table a) :: s)
    | .call dst =>
      let a ← called
      exec make called rest ((dst, .table a) :: s)
    | .link dst p => exec make called rest ((dst, .link p) :: s)
    | .pair dst i j =>
      let some (.table a) := s.lookup i | failure
      let some (.link p) := s.lookup j | failure
      exec make called rest ((dst, .store a p) :: s)
    | .copy dst src =>
      let value ← s.lookup src
      exec make called rest ((dst, value) :: s)
    | .skip => exec make called rest s
    | .exit src => s.lookup src

structure Program where
  mkTable : List Step
  mkStore : List Step

def program : Program := @program@

def zero : Descriptor := ⟨.null, 0, 0⟩
def empty : Aggregate := ⟨zero, zero, zero, zero⟩

def build (p : Program) (make : Supply) : Option Aggregate := do
  let .table a ← exec make none p.mkTable [] | failure
  return a

def supply : Supply := fun _ v => v

def construct (p : Program) :=
  exec supply (build p supply) p.mkStore []

theorem positions (make : Supply) :
    build program make =
      some ⟨make 0 zero, make 1 zero, make 2 zero, make 3 zero⟩ := by rfl

theorem wrapped (called : Option Aggregate) :
    exec supply called program.mkStore [] = called.map (fun a => .store a .null) := by
  cases called <;> rfl

theorem fields :
    build program supply = some empty ∧ construct program = some (.store empty .null) := by
  rw [construct, wrapped, positions]
  exact ⟨rfl, rfl⟩

def view (f : Descriptor → FreshCore.Cell) (a : Aggregate) : TableState :=
  FreshCore.columns (f a.a) (f a.b) (f a.c) (f a.d)

-- Compare all four positions against the projected Core body before
-- specializing the descriptors to indistinguishable empty vectors.
theorem symbolic (make : Supply) (f : Descriptor → FreshCore.Cell) :
    (build program make).map (view f) =
      FreshCore.asTable (FreshCore.tableBody (fun i => f (make i zero))) := by
  rw [positions, FreshCore.positions]
  rfl

-- The empty representation needs no backing allocation. A descriptor
-- with a nonzero capacity would require a separate heap relation.
def decode (a : Aggregate) : Option TableState :=
  if a = empty then some (view (fun v => ([], v.cap)) a) else none

def table := (build program supply).bind decode

def asStore (p : Program) : Option State := do
  let .store a .null ← construct p | failure
  let t ← decode a
  return ⟨t, []⟩

def store := asStore program

theorem table_eq : table = some initial := by
  rw [table, fields.1]
  change decode empty = some initial
  simp [decode, view, empty, zero, FreshCore.columns, initial]
  rfl

theorem store_eq : store = some start := by
  have h := table_eq
  rw [table, fields.1] at h
  change decode empty = some initial at h
  rw [store, asStore, fields.2]
  simp [h, start]

theorem agrees : table = FreshCore.table ∧ store = FreshCore.store := by
  rw [table_eq, store_eq, FreshCore.table_eq, FreshCore.store_eq]
  exact ⟨rfl, rfl⟩

@edits@

private def labels : Supply := fun i v => { v with cap := i }

theorem changedOrder :
    (build program labels).map (fun a => a.b.cap) = some 1 ∧
    (build permuted labels).map (fun a => a.b.cap) = some 3 ∧
    (build repeated labels).map (fun a => a.b.cap) = some 0 ∧
    build permuted supply = some empty ∧ build repeated supply = some empty := by decide +kernel

theorem changedBucket :
    build missingVector supply = none ∧
    (build stackBuffer supply).map (fun a => a.a.ptr) = some .automatic ∧
    (build badLength supply).map (fun a => a.c.len) = some 1 ∧
    (build badCapacity supply).map (fun a => a.d.cap) = some 1 ∧
    asStore stackBuffer = none ∧ asStore badLength = none ∧ asStore badCapacity = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem changedStore :
    construct missingCall = none ∧ construct missingLink = none ∧
    construct stackLink = some (.store empty .automatic) ∧ asStore stackLink = none ∧
    construct missingPair = none ∧ construct missingCopy = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

run_cmd do
  checkNativeProofAxioms ``positions
  checkNativeProofAxioms ``wrapped
  checkNativeProofAxioms ``fields
  checkNativeProofAxioms ``symbolic
  checkNativeProofAxioms ``table_eq
  checkNativeProofAxioms ``store_eq
  checkNativeProofAxioms ``agrees
  checkNativeProofAxioms ``changedOrder
  checkNativeProofAxioms ``changedBucket
  checkNativeProofAxioms ``changedStore

end NativeProof.FreshC
