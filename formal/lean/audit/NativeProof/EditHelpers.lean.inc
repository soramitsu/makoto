import UndoCore

/-!
Two small callees of put and delete. The outer option distinguishes an
invalid execution from a checked depth error or a successful unit return.
The link interpreter reuses undo's linear slots and gives the new box a
fresh token. A dropped next field must be reinitialized before the box
can be moved again.
-/
namespace NativeProof.EditHelpers
open HistoryTable HistoryRun HistoryOwnership

namespace Depth

inductive Local where
  | count (n : Nat)
  | test (ok : Bool)
  | error
  | result (depth : Option Nat)

abbrev Slots := List (Nat × Local)
abbrev Expr := Stack → Slots → Option Local
abbrev Next := Slots → Option (Option Nat)
abbrev Step := Stack → Next → Next

def literal (n : Nat) : Expr := fun _ _ => some (.count n)
def copy (i : Nat) : Expr := fun _ s => s.lookup i
def tag : Expr := fun xs _ => some (.count (if xs.isEmpty then 0 else 1))
def load : Expr := fun xs _ => xs.head?.map (fun n => .count n.depth)
def allocError : Expr := fun _ _ => some .error

def equal (a b : Expr) : Expr := fun xs s => do
  let .count i ← a xs s | failure
  let .count j ← b xs s | failure
  return .test (decide (i = j))

def add (a b : Expr) : Expr := fun xs s => do
  let .count i ← a xs s | failure
  let .count j ← b xs s | failure
  if i + j < 2^64 then return .count (i + j) else failure

def variant (index : Nat) (payload : Expr) : Expr := fun xs s => do
  match index, ← payload xs s with
  | 0, .count n => return .result (some n)
  | 1, .error => return .result none
  | _, _ => failure

def block : List Step → Step
  | [], _, next => next
  | op :: more, xs, next => op xs (block more xs next)

def bind (dst : Nat) (value : Expr) : Step := fun xs next s => do
  let v ← value xs s
  next ((dst, v) :: s)

def check (v : Nat) : Step := fun xs next s => do
  let .count actual ← tag xs s | failure
  if actual = v then next s else failure

def branch (cond : Expr) (yes no : List Step) : Step := fun xs next s => do
  let .test ok ← cond xs s | failure
  block (if ok then yes else no) xs next s

def exit (op : Expr) : Step := fun xs _ s => do
  let .result r ← op xs s | failure
  return r

def run (ops : List Step) (xs : Stack) := block ops xs (fun _ => none) []

def body : List Step :=
@depth@

def limit : Nat := 2^64 - 1

theorem present (n : Node) (ns : Stack) :
    run body (n :: ns) =
      if n.depth = limit then some none
      else if n.depth + 1 < 2^64 then some (some (n.depth + 1)) else none := by
  change _ = if n.depth = 18446744073709551615 then some none else
    if n.depth + 1 < 2^64 then some (some (n.depth + 1)) else none
  by_cases eq : n.depth = 18446744073709551615
  · simp [run, body, block, bind, copy, load, tag, check, equal, literal, branch, variant, allocError, exit, List.lookup, eq]
  · by_cases fit : n.depth + 1 < 2^64 <;>
      simp [run, body, block, bind, copy, load, tag, check, equal, literal, branch, add, variant, exit, List.lookup, eq, fit]

theorem correct (xs : Stack) (ok : stackOK xs) :
    run body xs = some (if depth xs < 2^64 then some (depth xs) else none) := by
  cases xs with
  | nil => rfl
  | cons n ns =>
    have bound : n.depth < 2^64 := ok.2.1
    rw [present, depth]
    unfold limit
    split <;> split <;> first | rfl | omega

private def early : List Step :=
@early@

private def overflow : List Step :=
@overflow@

theorem changedDepth (n : Node) :
    run early [{ n with depth := limit - 1 }] = some none ∧
    run body [{ n with depth := limit - 1 }] = some (some limit) ∧
    run overflow [{ n with depth := limit }] = none ∧
    run body [{ n with depth := limit }] = some none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

run_cmd do
  checkNativeProofAxioms ``present
  checkNativeProofAxioms ``correct
  checkNativeProofAxioms ``changedDepth

end Depth

namespace Link
open UndoCore

-- The detached box has a slot distinct from an initialized register.
-- The placeholder tail is inaccessible to ordinary Move or Copy.
def dropRest (i : Nat) : Step := fun next s => checked next do
  let (.box head tail, s) ← take s (.reg i) | failure
  let s ← put s (.boxed i 2) (.box head [])
  return { s with released := tail.map Prod.fst ++ s.released }

def setRest (i : Nat) (op : Operand) : Step := fun next s => checked next do
  let (.history xs, s) ← read s op | failure
  let (.box head [], s) ← take s (.boxed i 2) | failure
  put s (.reg i) (.box head xs)

-- The helper returns unit. The success flag here belongs only to the
-- internal interpreter. A caller obtains the table and chain below.
def finish : Step := fun _ s =>
  match take s (.field 0 0) with
  | some (.table id t, rest) =>
    match take rest (.field 0 1) with
    | some (.history xs, out) =>
      if out.slots.isEmpty then .done ⟨id, t, xs, out.dropped, out.released, out.calls, .yes⟩
      else .fault
    | _ => .fault
  | _ => .fault

private def initial (t : TableState) (l : Ledger) (n : Node) (tail : Chain) : Frame :=
  let s := init t l.live
  { s with slots := (.reg 1, .box (l.issued + 1, n) tail) :: s.slots }

private def swapped (t : TableState) (l : Ledger) (n : Node) (tail : Chain) : Frame :=
  { slots := [(.reg 5, .history l.live), (.field 0 1, .history []),
              (.reg 2, .box (l.issued + 1, n) tail), (.field 0 0, .table .original t)] }

private def installed (t : TableState) (l : Ledger) (n : Node) (tail : Chain) : Frame :=
  { slots := [(.reg 2, .box (l.issued + 1, n) l.live),
              (.field 0 1, .history []), (.field 0 0, .table .original t)]
    released := tail.map Prod.fst ++ [] }

private theorem swap (more : List Step) (next : Next) (t : TableState) (l : Ledger)
    (n : Node) (tail : Chain) :
    block (assign (.reg 2) (.move 1) :: emptyStack 3 ::
      replace 4 (.field 0 1) (.move 3) :: assign (.reg 5) (.move 4) :: more)
      next (initial t l n tail) = block more next (swapped t l n tail) := by rfl

private theorem install (more : List Step) (next : Next) (t : TableState) (l : Ledger)
    (n : Node) (tail : Chain) :
    block (dropRest 2 :: setRest 2 (.move 5) :: more) next (swapped t l n tail) =
      block more next (installed t l n tail) := by rfl

private theorem returnBox (next : Next) (t : TableState) (l : Ledger) (n : Node) (tail : Chain) :
    block [someBox 6 (.move 2), release (.field 0 1), assign (.field 0 1) (.move 6), finish]
      next (installed t l n tail) =
      .done ⟨.original, t, (l.issued + 1, n) :: l.live, [], tail.map Prod.fst ++ [], [], .yes⟩ := by rfl

def run (ops : List Step) (t : TableState) (l : Ledger) (n : Node) (tail : Chain) :
    Option (TableState × Ledger) :=
  match block ops (fun _ => .fault) (initial t l n tail) with
  | .done ⟨.original, table, xs, [], released, [], _⟩ =>
    some (table, ⟨l.issued + 1, xs, released ++ l.released⟩)
  | _ => none

def body : List Step :=
@link@

theorem linked (t : TableState) (l : Ledger) (n : Node) :
    run body t l n [] = some (t, advance l (.link n)) := by
  rw [run, body, swap, install, returnBox]
  rfl

-- For a nonempty pending tail this describes the release list only.
-- Public callers pass an empty tail. No disjointness is assumed here.
theorem displaced (t : TableState) (l : Ledger) (n : Node) (tail : Chain) :
    run body t l n tail = some (t, ⟨l.issued + 1, (l.issued + 1, n) :: l.live,
      (tail.map Prod.fst ++ []) ++ l.released⟩) := by
  rw [run, body, swap, install, returnBox]

private def lost : List Step :=
@lost@

private def duplicate : List Step :=
@duplicate@

theorem changedLink (t : TableState) (l : Ledger) (n : Node) :
    run lost t l n [] = none ∧ run duplicate t l n [] = none := by
  constructor
  · rw [run, lost, swap]
    rfl
  · rw [run, duplicate, swap, install]
    rfl

run_cmd do
  checkNativeProofAxioms ``linked
  checkNativeProofAxioms ``displaced
  checkNativeProofAxioms ``changedLink

end Link
end NativeProof.EditHelpers
