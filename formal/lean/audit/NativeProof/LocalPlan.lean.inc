import HeaderPlan

/-!
Follow the owners of the by-value arguments, the removed key and the
saved value. The decision uses the input, first matching index, contents
before the call and the refusal schedule. A zero owner is an empty
descriptor. The kind tells us whether a value was present at all.
-/
namespace NativeProof.LocalPlan
open PayloadFixture (Arguments arguments)
open PayloadLedger (nonzero)
open TableReplay (Input inputs)
open PlainDecision (choices)
open TransferPlan (Inventory previous)
open ObservedHistory (index)

-- 0 missed removal, 1 refused append, 2 append, 3 replacement, 4 erase.
-- Ticks count completed allocator events within one call.
structure Row where
  kind : Nat
  key : Nat
  value : Nat
  first : Nat
  prior : Nat
  start : Nat
  ready : Nat
  finish : Nat
  deriving DecidableEq, Repr

def drops (kind key value first : Nat) : List Nat :=
  nonzero (match kind with
    | 1 => [key, value]
    | 3 => [key]
    | 4 => [first]
    | _ => [])

def route (x : Input) (a : Arguments) (r : PlainPlan.Row) (before : Inventory)
    (hit : Option Nat) : Row :=
  let key := a.1.1
  let value := (a.2.getD (0,0)).1
  let old := index before (SearchRead.bucket x.key)
  let saved := (hit.bind fun j => old[j]?).getD (0,0)
  let kind := match x.value, hit with
    | none, none => 0
    | some _, none => if r.len = r.cap ∧ x.failAt = 1 then 1 else 2
    | some _, some _ => 3
    | none, some _ => 4
  let first := if kind = 4 then saved.1 else 0
  let start := (nonzero [key,value]).length
  let ready := if kind = 2 ∧ r.len = r.cap then start + (if r.cap = 0 then 1 else 2) else start
  ⟨kind, key, value, first, saved.2, start, ready, ready + (drops kind key value first).length⟩

def plan : List Row :=
  (inputs.zip (arguments.zip (PlainPlan.rows.zip (previous.zip choices)))).map
    fun (x, a, r, before, hit) => route x a r before hit

def Row.inside (r : Row) := drops r.kind r.key r.value r.first
def Row.previous (r : Row) := if r.kind = 3 ∨ r.kind = 4 then some r.prior else none
def Row.caller (r : Row) :=
  nonzero ((if r.kind = 0 ∨ r.kind = 4 then [r.key] else []) ++ r.previous.toList)

def count (kind : Nat) := (plan.filter fun r => r.kind == kind).length

theorem totals :
    plan.length = 35 ∧ count 0 = 4 ∧ count 1 = 5 ∧ count 2 = 10 ∧ count 3 = 6 ∧ count 4 = 10 := by
  decide +kernel

-- A failed index lookup must never masquerade as a present empty value.
theorem choices_valid :
    choices.length = plan.length ∧
    (inputs.zip (previous.zip choices)).all (fun (x, before, hit) =>
      let old := index before (SearchRead.bucket x.key)
      decide (hit.isSome = (hit.bind fun j => old[j]?).isSome)) = true := by
  decide +kernel

-- Retain all descriptor positions in the order in which the local
-- operands meet the bucket. This includes descriptors with ID zero.
abbrev Port := Nat × Nat × List Nat

def Row.ports (r : Row) : List Port :=
  match r.kind with
  | 2 => [(1, r.ready, [r.key, r.value])]
  | 3 => [(5, r.start, [r.prior]), (2, r.start, [r.value])]
  | 4 => [(3, r.start, [r.first, r.prior])]
  | _ => []

def port (op : TransferPlan.Op) : Option Port :=
  if op.src = 0 ∨ op.dst = 0 then some (op.kind, op.tick, op.owners) else none

theorem transfers :
    plan.map Row.ports = TransferPlan.plan.map (List.filterMap port) ∧
    (plan.flatMap Row.ports).length = 32 ∧
    ((plan.flatMap Row.ports).flatMap (fun p => p.2.2)).length = 52 := by
  decide +kernel

theorem releases :
    plan.map Row.inside = PayloadReplay.recorded.calls.map PayloadReplay.Call.inside ∧
    plan.map Row.caller = PayloadReplay.recorded.calls.map PayloadReplay.Call.caller ∧
    plan.map Row.previous = PayloadReplay.recorded.calls.map PayloadReplay.Call.previous ∧
    plan.map (fun r => r.kind == 1) = PayloadReplay.recorded.calls.map PayloadReplay.Call.error := by
  decide +kernel

-- Each release of a payload occurs after the reservation and before
-- the next call. Distinguish frees in the callee from the caller's.
theorem timeline :
    plan.map Row.start = HeaderPlan.plan.map HeaderPlan.Edit.tick ∧
    plan.map Row.ready = HeaderPlan.plan.map HeaderPlan.Edit.ready ∧
    (plan.zip ArenaTrace.plan).all (fun (r, es) =>
      decide (r.start ≤ r.ready ∧ r.finish = r.ready + r.inside.length ∧
        es.length = r.finish + r.caller.length ∧
        (es.drop r.ready).take r.inside.length = r.inside.map ArenaTrace.Action.free ∧
        es.drop r.finish = r.caller.map ArenaTrace.Action.free)) = true := by
  decide +kernel

theorem counts :
    (plan.flatMap Row.inside).length = 21 ∧ (plan.flatMap Row.caller).length = 22 ∧
    (plan.flatMap fun r => r.inside ++ r.caller).length = 43 ∧
    (plan.filterMap Row.previous).length = 16 ∧
    ((plan.filterMap Row.previous).filter (· == 0)).length = 6 ∧
    (nonzero (plan.filterMap Row.previous)).length = 10 := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``totals
  checkNativeProofAxioms ``choices_valid
  checkNativeProofAxioms ``transfers
  checkNativeProofAxioms ``releases
  checkNativeProofAxioms ``timeline
  checkNativeProofAxioms ``counts

end NativeProof.LocalPlan
