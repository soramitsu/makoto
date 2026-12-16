import PlainDecision
import PlainPlan

/-!
Predict the untagged transfers at each call from the previous logical
inventory, the search result, the incoming arguments and any growth
grant. The event index counts earlier allocation events in that call.
One ID per 24-byte field keeps even an unallocated empty vector. Zero
in a bucket operand indicates the argument or local side of an assignment.
-/
namespace NativeProof.TransferPlan
open TableReplay (Input Report inputs reports)
open PlainPlan (Row rows)
open PlainDecision (choices)
open PayloadFixture (Arguments arguments)
open PayloadLedger (Buffers buffers)
open PayloadReplay (recorded)
open ObservedHistory (Four index four)

-- 0 copy on growth, 1 append, 2 replace value, 3 save removed pair,
-- 4 shift remaining pairs, 5 save replaced value.
structure Op where
  kind : Nat
  tick : Nat
  src : Nat
  srcOff : Nat
  dst : Nat
  dstOff : Nat
  owners : List Nat
  deriving DecidableEq, Repr

abbrev Chain := List (Nat × Nat)
abbrev Inventory := Four Chain

def fields (xs : Chain) : List Nat := xs.flatMap fun e => [e.1, e.2]

def call (before : Inventory) (x : Input) (r : Row) (hit : Option Nat)
    (a : Arguments) (b : Buffers) (out : Report) : List Op :=
  let old := index before (SearchRead.bucket x.key)
  let tick := r.purchases.length
  match hit, a.2 with
  | some j, some v =>
    let prior := (old[j]?.getD (0, 0)).2
    [⟨5, tick, r.buffer, j*48+24, 0, 0, [prior]⟩,
     ⟨2, tick, 0, 0, r.buffer, j*48+24, [v.1]⟩]
  | some j, none =>
    let e := old[j]?.getD (0, 0)
    [⟨3, tick, r.buffer, j*48, 0, 0, [e.1, e.2]⟩,
     ⟨4, tick, r.buffer, (j+1)*48, r.buffer, j*48, fields (old.drop (j+1))⟩]
  | none, none => []
  | none, some v =>
    if out.error then [] else
    let write : Op := ⟨1, tick, 0, 0, r.buffer, old.length*48, [a.1.1, v.1]⟩
    if b.grant = 0 then [write] else
    if r.buffer = 0 then [{write with tick := tick+1, dst := b.grant}] else
    [⟨0, tick+1, r.buffer, 0, b.grant, 0, fields old⟩,
     {write with tick := tick+2, dst := b.grant}]

def empty : Inventory := four (fun _ => [])

def previous := empty :: recorded.calls.map PayloadReplay.Call.buckets

def plan : List (List Op) :=
  (previous.zip (inputs.zip (rows.zip (choices.zip (arguments.zip (buffers.zip reports)))))).map
    fun (before, x, r, hit, a, b, out) => call before x r hit a b out

def count (k : Nat) := (plan.flatten.filter fun op => op.kind == k).length

theorem totals :
    plan.length = 35 ∧ plan.flatten.length = 45 ∧
    count 0 = 3 ∧ count 1 = 10 ∧ count 2 = 6 ∧ count 3 = 10 ∧ count 4 = 10 ∧ count 5 = 6 := by
  decide +kernel

def widths (k : Nat) :=
  (plan.flatten.filter (fun op => op.kind == k)).map fun op => op.owners.length

theorem layout :
    widths 0 = [2, 4, 8] ∧ widths 4 = [4, 0, 4, 2, 2, 0, 0, 0, 0, 0] ∧
    (plan.flatten.map (fun o => o.owners.length)).sum = 78 ∧
    (plan.filter List.isEmpty).length = 9 := by
  decide +kernel

-- Replay the planned accesses on descriptor arrays. The replay starts
-- with empty buckets. Each subsequent call inherits the storage IDs and
-- complete field sequences produced by execution of the last call.
abbrev Bucket := Nat × List Nat
abbrev Image := Four Bucket

structure Effect where
  buckets : Image
  previous : Option Nat
  inside : List Nat
  caller : List Nat
  deriving DecidableEq

structure Context where
  slot : Fin 4
  args : Arguments
  grant : Nat
  refused : Bool

def contexts (rs : List Report) : List Context :=
  (inputs.zip (arguments.zip (buffers.zip rs))).map fun (x, a, b, r) =>
    ⟨SearchRead.bucket x.key, a, b.grant, r.error⟩

def expectedEffect (c : PayloadReplay.Call) (b : Buffers) : Effect :=
  let cells := four fun i => (index b.storage i, fields (index c.buckets i))
  ⟨cells, c.previous, c.inside, c.caller⟩

def effects (cs : List PayloadReplay.Call) := List.zipWith expectedEffect cs buffers

def initial : Image := four fun _ => (0, [])

private def finish (s : Image) (c : Context) (after : Bucket) (saved : Option Nat)
    (drops : List Nat) : Effect :=
  let next := four fun i => if i = c.slot then after else index s i
  let query := if c.args.2.isNone then [c.args.1.1] else []
  ⟨next, saved, PayloadLedger.nonzero drops, PayloadLedger.nonzero (query ++ saved.toList)⟩

-- The copy runs between allocation and release. An append on a fresh
-- empty bucket has no copy or old release. Assignments must consume the
-- exact operands of this call, including any empty vectors.
private def append (s : Image) (c : Context) (data : Bucket) (tick : Nat)
    (value : Nat) (w : Op) : Option Effect := do
  guard (data.1 ≠ 0 ∧ w.kind = 1 ∧ w.tick = tick ∧ w.src = 0 ∧ w.srcOff = 0 ∧
    w.dst = data.1 ∧ w.dstOff = data.2.length * 24 ∧ w.owners = [c.args.1.1, value])
  return finish s c (w.dst, data.2 ++ w.owners) none []

private def save (before : Bucket) (tick : Nat) (op : Op) : Bool :=
  let i := op.srcOff / 24
  decide (before.1 ≠ 0 ∧ op.tick = tick ∧ op.src = before.1 ∧ op.dst = 0 ∧ op.dstOff = 0 ∧
    op.srcOff = i * 24 ∧ i + op.owners.length ≤ before.2.length ∧
    op.owners = (before.2.drop i).take op.owners.length)

def execute (s : Image) (c : Context) (ops : List Op) : Option Effect := do
  let tick := (ArenaPlan.payloads c.args).length
  let old := index s c.slot
  if c.refused then
    guard (c.grant = 0 ∧ ops = [])
    let value ← c.args.2
    return finish s c old none [c.args.1.1, value.1]
  match ops, c.args.2 with
  | [], none =>
    guard (c.grant = 0)
    return finish s c old none []
  | [w], some v =>
    if c.grant = 0 then append s c old tick v.1 w else
    guard (old = (0, []))
    append s c (c.grant, []) (tick+1) v.1 w
  | [read, w], some v =>
    if c.grant ≠ 0 then
      guard (read.kind = 0 ∧ read.tick = tick+1 ∧ read.src ≠ 0 ∧ read.src ≠ read.dst ∧
        read.src = old.1 ∧ read.dst = c.grant ∧ read.srcOff = 0 ∧ read.dstOff = 0 ∧
        read.owners = old.2)
      append s c (read.dst, read.owners) (tick+2) v.1 w
    else
      guard (save old tick read ∧ read.kind = 5 ∧ read.srcOff % 48 = 24 ∧
        read.owners.length = 1 ∧ w.kind = 2 ∧ w.tick = tick ∧ w.src = 0 ∧ w.srcOff = 0 ∧
        w.dst = old.1 ∧ w.dstOff = read.srcOff ∧ w.owners = [v.1])
      let i := w.dstOff / 24
      let data := old.2.take i ++ w.owners ++ old.2.drop (i+1)
      return finish s c (w.dst, data) read.owners.head? [c.args.1.1]
  | [read, move], none =>
    guard (c.grant = 0 ∧ save old tick read ∧ read.kind = 3 ∧ read.srcOff % 48 = 0 ∧
      read.owners.length = 2 ∧ move.kind = 4 ∧ move.tick = tick ∧ move.src = old.1 ∧
      move.dst = old.1 ∧ move.dstOff = read.srcOff ∧ move.srcOff = move.dstOff + 48 ∧
      move.owners = old.2.drop (move.srcOff / 24))
    let data := old.2.take (move.dstOff / 24) ++ move.owners
    return finish s c (move.dst, data) read.owners[1]? (read.owners.take 1)
  | _, _ => none

def run (s : Image) : List Context → List (List Op) → Option (List Effect)
  | [], [] => some []
  | c :: cs, ops :: rest => do
    let after ← execute s c ops
    let more ← run after.buckets cs rest
    return after :: more
  | _, _ => none

theorem replay : run initial (contexts reports) plan = some (effects recorded.calls) := by
  decide +kernel

theorem agreement :
    ∃ last steps,
      PayloadHistory.run PayloadFixture.supply 0
        (PayloadCleanup.start PayloadObserved.empty PayloadFixture.bank) inputs =
          some (last, steps, PayloadHistory.replies reports) ∧
      (TableReplay.replay HistoryTable.initial inputs).bind
        (fun rs => run initial (contexts rs) plan) =
          some (effects (PayloadReplay.observe steps).calls) := by
  obtain ⟨last, steps, ran, same, _⟩ := PayloadObserved.full
  refine ⟨last, steps, ran, ?_⟩
  rw [TableReplay.confirmed, Option.bind_some, same]
  exact replay

-- All of these replays retain the same inputs and allocation ledger.
-- In particular, omitting a zero-byte move leaves the table untouched
-- but fails to account for the actual library call.
private def accepts (ops : List (List Op)) : Bool :=
  (run initial (contexts reports) ops).isSome

theorem controls :
    accepts plan = true ∧
    accepts (plan.modify 9 List.reverse) = false ∧
    accepts (plan.modify 9 (fun group => group.modify 1 fun o => {o with tick := o.tick - 1})) = false ∧
    accepts (plan.modify 15 (fun group => group.modify 0 fun o => {o with srcOff := 0})) = false ∧
    accepts (plan.modify 21 (fun group => group.modify 1 fun o => {o with owners := o.owners.reverse})) = false ∧
    accepts (plan.modify 22 (List.take 1)) = false := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``totals
  checkNativeProofAxioms ``layout
  checkNativeProofAxioms ``replay
  checkNativeProofAxioms ``agreement
  checkNativeProofAxioms ``controls

end NativeProof.TransferPlan
