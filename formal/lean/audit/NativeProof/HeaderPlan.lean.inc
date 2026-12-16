import TransferPlan
import GrowC

/-!
Plan the edits to the four bucket headers, using pre-call search results
and a counter for allocation serials. Predict grants, failures and lengths
without consulting the post-call table or allocation ledger. Check those
predictions against both observations and the ordered transfer plan.
-/
namespace NativeProof.HeaderPlan
open ObservedHistory (Four four index)
open TableReplay (Input Report inputs reports)
open PlainPlan (Row rows)
open PlainDecision (choices)
open PayloadLedger (Buffers buffers)
open ArenaTrace (Action)

structure Header where
  buffer : Nat
  len : Nat
  cap : Nat
  deriving Repr, DecidableEq

-- Kind 0 keeps the header on a replacement or miss. Kind 1 is a
-- refused append, kind 2 an append and kind 3 a successful removal.
structure Edit where
  slot : Nat
  old : Nat
  len : Nat
  cap : Nat
  tick : Nat
  kind : Nat
  fresh : Nat
  deriving Repr, DecidableEq

def Edit.target (e : Edit) := if e.cap = 0 then 1 else e.cap * 2
def Edit.capacity (e : Edit) := if e.fresh = 0 then e.cap else e.target
def Edit.storage (e : Edit) := if e.fresh = 0 then e.old else e.fresh
def Edit.length (e : Edit) :=
  if e.kind = 2 then e.len + 1 else if e.kind = 3 then e.len - 1 else e.len

-- Ticks count completed allocation events. A copy runs between the
-- grant and the free. A refusal emits neither.
def Edit.ready (e : Edit) :=
  if e.fresh = 0 then e.tick else if e.old = 0 then e.tick + 1 else e.tick + 2

def Edit.before (e : Edit) : Header := ⟨e.old, e.len, e.cap⟩
def Edit.after (e : Edit) : Header := ⟨e.storage, e.length, e.capacity⟩

def edit (last : Nat) (x : Input) (r : Row) (hit : Option Nat) : Edit :=
  let tick := r.purchases.length
  let kind := match x.value, hit with
    | none, some _ => 3
    | some _, none => if r.len = r.cap ∧ x.failAt = 1 then 1 else 2
    | _, _ => 0
  let grant := if kind = 2 ∧ r.len = r.cap then last + tick + 1 else 0
  ⟨(SearchRead.bucket x.key).val, r.buffer, r.len, r.cap, tick, kind, grant⟩

def build (last : Nat) : List (Input × Row × Option Nat) → List Edit
  | [] => []
  | (x, r, hit) :: xs =>
    let e := edit last x r hit
    e :: build (if e.fresh = 0 then last + e.tick else e.fresh) xs

def plan : List Edit := build 0 (inputs.zip (rows.zip choices))

theorem slots : ∀ e ∈ plan, e.slot < 4 := by decide +kernel

def count (kind : Nat) := (plan.filter fun e => e.kind == kind).length

theorem totals :
    plan.length = 35 ∧ count 0 = 10 ∧ count 1 = 5 ∧ count 2 = 10 ∧ count 3 = 10 ∧
    (plan.filter fun e => e.fresh != 0).length = 7 ∧
    (plan.filter fun e => e.fresh != 0 && e.old != 0).length = 3 ∧
    (plan.map Edit.tick).sum = 43 := by decide +kernel

abbrev Image := Four Header

def initial : Image := four fun _ => ⟨0, 0, 0⟩

def snapshot (r : Report) (b : Buffers) : Image :=
  four fun i => ⟨index b.storage i, (index r.buckets i).length, index r.capacity i⟩

def history := List.zipWith snapshot reports buffers
def prior := initial :: history

def update (t : Image) (e : Edit) : Image :=
  four fun i => if i.val = e.slot then e.after else index t i

theorem untouched (t : Image) (e : Edit) (i : Fin 4) (other : i.val ≠ e.slot) :
    index (update t e) i = index t i := by
  rw [update, ObservedHistory.index_four, if_neg other]

def run (t : Image) : List Edit → Option (List Image)
  | [] => some []
  | e :: es => do
    if h : e.slot < 4 then
      guard (index t ⟨e.slot, h⟩ = e.before)
      let next := update t e
      let tail ← run next es
      return next :: tail
    else none

theorem replay : run initial plan = some history ∧ history.length = 35 := by
  decide +kernel

theorem agreement :
    (FreshCore.table.bind (fun t => TableReplay.replay t inputs)).map
      (fun rs => List.zipWith snapshot rs buffers) = run initial plan := by
  rw [TableReplay.direct, Option.map_some, replay.1]
  rfl

def Edit.valid (e : Edit) :=
  decide (e.slot < 4 ∧ e.len ≤ e.cap ∧ e.cap ≤ 8 ∧ (e.old = 0 ↔ e.cap = 0) ∧
    e.kind ≤ 3 ∧ (e.fresh ≠ 0 ↔ e.kind = 2 ∧ e.len = e.cap) ∧
    (e.kind = 1 → e.len = e.cap) ∧ (e.kind = 3 → e.len > 0))

def ptr (n : Nat) : Option Nat := if n = 0 then none else some n

-- Use the projected C growth helper with serials as abstract pointer
-- names. No request occurs for appends with spare capacity.
def Edit.growth (e : Edit) : GrowC.Receipt :=
  GrowC.requested e.len e.cap 1 (ptr e.old) (ptr e.fresh)

def Edit.requests (e : Edit) :=
  if (e.kind = 1 ∨ e.kind = 2) ∧ e.len = e.cap then [48 * e.target] else []

def Edit.events (e : Edit) : List GrowC.Event :=
  let alloc := e.requests.map (fun n => GrowC.Event.alloc n (ptr e.fresh))
  if e.old = 0 ∨ e.fresh = 0 then alloc else
    alloc ++ [.copy e.old e.fresh (48 * e.cap), .release e.old]

theorem growth :
    plan.all Edit.valid = true ∧
    plan.map Edit.requests = reports.map Report.requests ∧
    plan.map (fun e => e.kind == 1) = reports.map Report.error ∧
    ∀ e ∈ plan, e.kind = 1 ∨ e.kind = 2 →
      e.growth = ⟨e.kind == 2, e.capacity, ptr e.storage, e.events⟩ := by
  decide +kernel

def Edit.actions (e : Edit) : List Action :=
  if e.fresh = 0 then [] else
    .grant e.fresh (48 * e.capacity) :: (if e.old = 0 then [] else [.free e.old])

def purchases (r : Row) := r.purchases.map fun a => Action.grant a.1 a.2

theorem timeline :
    ArenaTrace.plan.length = plan.length ∧
    plan.map Edit.tick = rows.map (fun r => r.purchases.length) ∧
    plan.map Edit.fresh = buffers.map Buffers.grant ∧
    plan.map Edit.slot = rows.map Row.slot ∧
    List.zipWith (fun e es => es.take e.ready) plan ArenaTrace.plan =
      List.zipWith (fun r e => purchases r ++ e.actions) rows plan ∧
    (plan.zip ArenaTrace.plan).all (fun z => z.1.ready ≤ z.2.length) = true := by
  decide +kernel

def Edit.moves (e : Edit) (hit : Option Nat) : List (Nat × Nat) :=
  match e.kind with
  | 0 => if hit.isSome then [(5, e.tick), (2, e.tick)] else []
  | 2 => (if e.old ≠ 0 ∧ e.fresh ≠ 0 then [(0, e.tick+1)] else []) ++ [(1, e.ready)]
  | 3 => [(3, e.tick), (4, e.tick)]
  | _ => []

theorem transfers :
    List.zipWith Edit.moves plan choices =
      TransferPlan.plan.map (List.map fun op => (op.kind, op.tick)) := by
  decide +kernel

theorem controls :
    run initial (plan.modify 1 fun e => {e with kind := 2}) = none ∧
    run initial (plan.modify 2 fun e => {e with fresh := 1}) = none ∧
    run initial (plan.modify 9 fun e => {e with old := 0}) = none ∧
    run initial (plan.modify 21 fun e => {e with slot := 4}) = none ∧
    run initial (plan.modify 22 fun e => {e with kind := 0}) = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``slots
  checkNativeProofAxioms ``totals
  checkNativeProofAxioms ``untouched
  checkNativeProofAxioms ``replay
  checkNativeProofAxioms ``agreement
  checkNativeProofAxioms ``growth
  checkNativeProofAxioms ``timeline
  checkNativeProofAxioms ``transfers
  checkNativeProofAxioms ``controls

end NativeProof.HeaderPlan
