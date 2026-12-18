import LocalCGrowRequest
import HeaderPlan

/-!
Bind each kind-0 or kind-4 operation to the corresponding pre-call
bucket, search result, operation tick and request. This discharges the
range, capacity and timing obligations for these fixture cases. Addresses
and live bytes are still properties of an actual C environment. A serial
in the fixture plan is never treated as a machine address.
-/
namespace NativeProof.LocalCTransferPlan
open LocalCFrame (Memory Visible Agree)
open LocalCEvaluation (Policy Files matchesFiles)
open LocalCMoveArgs (GrowthSlots ShiftSlots shiftArgs growthArgs shiftLoads growthLoads)
open LocalCGrowRequest (oldSize newSize Storage)
open LocalCTransferLog (Clock ValidClock)
open LocalCTest (Order word)
open LocalCTransferCall (PreservedAt)

structure Call where
  row : Nat
  edit : HeaderPlan.Edit
  hit : Option Nat
  op : TransferPlan.Op

def moved (op : TransferPlan.Op) := op.kind == 0 || op.kind == 4

def calls : List Call :=
  ((HeaderPlan.plan.zip (PlainDecision.choices.zip TransferPlan.plan)).zipIdx).flatMap
    fun ((e, h, ops), i) => (ops.filter moved).map fun op => ⟨i+1, e, h, op⟩

def Call.clock (a : Call) : Clock := ⟨a.row, a.op.tick, true, false⟩
def Call.bytes (a : Call) := a.op.owners.length * 24
def Call.len (a : Call) := UInt64.ofNat a.edit.len
def Call.cap (a : Call) := UInt64.ofNat a.edit.cap
def Call.pos (a : Call) := UInt64.ofNat (a.hit.getD 0)

-- An erase uses the first matching index. A growth request occurs on
-- a miss with a full nonempty bucket and a new serial for the grant.
def Call.valid (a : Call) := decide (
  (1 ≤ a.row ∧ a.row ≤ 35 ∧ a.op.tick < 2^64) ∧
  (a.op.kind = 0 ∨ a.op.kind = 4))

def Call.copy (a : Call) := decide (a.op.kind = 0 →
    a.edit.kind = 2 ∧ a.hit = none ∧ a.edit.len = a.edit.cap ∧
    0 < a.edit.cap ∧ a.edit.cap ≤ 4 ∧ a.op.tick = a.edit.tick + 1 ∧
    a.op.src = a.edit.old ∧ a.op.dst = a.edit.fresh ∧
    a.op.src ≠ 0 ∧ a.op.dst ≠ 0 ∧ a.op.src ≠ a.op.dst ∧
    a.op.srcOff = 0 ∧ a.op.dstOff = 0 ∧ a.bytes = a.edit.len * 48)

def Call.erase (a : Call) := decide (a.op.kind = 4 →
    a.edit.kind = 3 ∧ a.hit = some a.pos.toNat ∧
    a.pos < a.len ∧ a.len ≤ a.cap ∧ a.cap ≤ 8 ∧
    a.len.toNat = a.edit.len ∧ a.cap.toNat = a.edit.cap ∧
    a.op.tick = a.edit.tick ∧ a.op.src = a.edit.old ∧ a.op.dst = a.edit.old ∧
    a.edit.old ≠ 0 ∧ a.op.srcOff = (a.pos+1).toNat * 48 ∧
    a.op.dstOff = a.pos.toNat * 48 ∧ a.bytes = LocalCMoveSites.count a.len a.pos)

theorem coverage :
    calls.map Call.op = TransferPlan.plan.flatten.filter moved ∧
    calls.all Call.valid = true ∧ calls.all Call.copy = true ∧ calls.all Call.erase = true ∧
    (calls.filter fun a => a.op.kind == 0).map (fun a => (a.row, a.bytes)) =
      [(10,48),(12,96),(15,192)] ∧
    (calls.filter fun a => a.op.kind == 4).map (fun a => (a.row, a.bytes)) =
      [(22,96),(23,0),(24,96),(26,48),(27,48),(28,0),(31,0),(32,0),(33,0),(34,0)] ∧
    (calls.filter fun a => a.op.kind == 4 && a.op.srcOff == a.edit.cap * 48).map Call.row =
      [32,33,34] := by
  decide +kernel

variable {a : Call} {v : Visible} {m t prior : Memory} {f g : Files}

theorem clock (seen : a ∈ calls) : ValidClock a.clock := by
  have ok := List.all_eq_true.mp coverage.2.1 a seen
  unfold Call.valid at ok
  obtain ⟨⟨lo,hi,bound⟩, _⟩ := of_decide_eq_true ok
  exact ⟨lo,hi,bound,rfl,rfl⟩

theorem growth {x : GrowthSlots} {s d : Nat}
    (p : Policy) (o : Order) (mem : Agree v m t) (io : matchesFiles f g)
    (seen : a ∈ calls) (kind : a.op.kind = 0)
    (objects : Storage v m prior x s d a.edit.len a.edit.cap) :
    let q := growthArgs d s (oldSize a.edit.cap) (newSize a.edit.cap)
    HeaderGrow.reserve a.edit.len a.edit.cap s (some d) =
      ⟨true, a.edit.target, some d, [.alloc (a.edit.target*48) (some d),
        .copy s d a.bytes, .release s]⟩ ∧
    q.width = a.bytes ∧
    PreservedAt p v m t f g a.clock .growth (LocalCMoveArgs.growth o x)
      q (growthLoads o x (oldSize a.edit.cap) (newSize a.edit.cap)) := by
  have ok := List.all_eq_true.mp coverage.2.2.1 a seen
  unfold Call.copy at ok
  obtain ⟨_,_,full,live,small,_,_,_,_,_,_,_,_,width⟩ := (of_decide_eq_true ok) kind
  obtain ⟨receipt,exactSize,paired⟩ :=
    LocalCGrowRequest.transfer p o (clock seen) mem io full live small objects
  rw [exactSize, ← width] at receipt
  exact ⟨receipt,exactSize.trans width.symm,paired⟩

theorem shift {x : ShiftSlots} {header base : Nat}
    (p : Policy) (o : Order) (mem : Agree v m t) (io : matchesFiles f g)
    (seen : a ∈ calls) (kind : a.op.kind = 4)
    (ptr : word v m x.v0 8 = some header) (data : word v m header 8 = some base)
    (length : word v m (header+8) 8 = some a.edit.len)
    (index : word v m x.index 8 = a.hit)
    (allocated : LocalCMoveSites.Allocation v m base (a.edit.cap*48))
    (items : LocalCMove.Readable m base (a.edit.len*48)) :
    let q := shiftArgs base a.len a.pos
    q.src = base + a.op.srcOff ∧ q.dst = base + a.op.dstOff ∧ q.width = a.bytes ∧
    PreservedAt p v m t f g a.clock .shift (LocalCMoveArgs.shift o x)
      q (shiftLoads o x header) := by
  have ok := List.all_eq_true.mp coverage.2.2.2.1 a seen
  unfold Call.erase at ok
  obtain ⟨_,matchAt,hit,room,small,len,cap,_,_,_,_,src,dst,width⟩ := (of_decide_eq_true ok) kind
  rw [matchAt] at index
  rw [← len] at length items
  rw [← cap] at allocated
  exact ⟨congrArg (base + ·) src.symm, congrArg (base + ·) dst.symm, width.symm,
    LocalCTransferCall.shift p o (clock seen) mem io ptr data length index
      allocated items hit room small⟩

run_cmd do
  checkNativeProofAxioms ``coverage
  checkNativeProofAxioms ``clock
  checkNativeProofAxioms ``growth
  checkNativeProofAxioms ``shift

end NativeProof.LocalCTransferPlan
