import CountMachine
import AdapterCall
import GroupedLedger

/-!
Relate the linked count-first cuts to the grouped execution for every
input row, including overlapping error conditions. Both versions use the
same 128-byte frame bound. Callers observe complete records at each
boundary. No order of physical stores is assumed by this interface.
-/
namespace NiuePay.A64.Count
open NiuePay.Batch ColumnMemory RecordMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem sameFast (n : Lengths) (i : Word) (t : Totals) (r : Row) :
    fastTree n i t r = Grouped.fastTree n i t r := by
  unfold fastTree Grouped.fastTree
  by_cases maintenance : r.k = 0
  · have notPayment : r.k ≠ 1 := by rw [maintenance]; decide
    rw [if_pos maintenance, if_neg notPayment, if_pos maintenance]
    by_cases valid : r.c ≤ r.s
    · have ok : ¬ r.s < r.c := by
        rw [BitVec.lt_def]
        exact Nat.not_lt.mpr (BitVec.le_def.mp valid)
      by_cases exactAmount : r.s - r.c = r.w
      · by_cases count : r.n = 0 <;>
          simp only [ok, valid, exactAmount, count, if_true, if_false, true_and, ite_self]
      · simp only [ok, exactAmount, if_false, false_and, and_false]
    · have borrow : r.s < r.c := by
        rw [BitVec.le_def] at valid
        exact BitVec.lt_def.mpr (Nat.lt_of_not_ge valid)
      simp only [borrow, valid, if_true, if_false, false_and]
  · simp only [maintenance, if_false]

theorem iterationEq : iteration = Grouped.iteration := by
  funext fast n i t r
  cases fast
  · exact liftedSlow n i t r
  · rw [liftedFast, Grouped.liftedFast, sameFast]

private def ofCut : Grouped.Cut → RoomPhase
  | .done out => .returned out
  | .loop fast i t => .head fast i t

private def keep (fast : Bool) : Phase Totals → RoomPhase
  | .entry => .entry
  | .returned out => .returned out
  | .head i t => .head fast i t

def machine (n : Lengths) (caller : Totals) (read : Word → Totals → Option Row) :
    Machine Totals RoomPhase where
  next
    | .entry => (entry n caller).map ofCut
    | .head fast i t => (read i t).bind fun r =>
        (iteration fast n i t r).map fun e => keep fast e.phase
    | .returned _ => none
  head h i t := ∃ fast, h = .head fast i t
  observe
    | .returned out => some out
    | _ => none

theorem machineEq : machine = Grouped.machine := by
  funext n caller read
  unfold machine
  rw [entryEq, iterationEq]
  rfl

def linked (n : Lengths) (caller : Totals) (rows : List Row) :=
  machine n caller fun i _ => rows[i.toNat]?

theorem execution (n : Lengths) (caller : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, BatchPost n caller rows out ∧
      (countCoreMachine n caller rows).returns .entry out ∧
      (linked n caller rows).returns .entry out ∧
      ∀ other, (countCoreMachine n caller rows).returns .entry other ∨
        (linked n caller rows).returns .entry other → out = other := by
  unfold linked
  rw [countCoreMachineEq, machineEq]
  exact Grouped.execution n caller rows size

/-- The raw branch destination and the decoded descriptors select the
same entry cuts on this image, including the empty successful slice. -/
def dispatch (slide : Word) (a : AdapterCall.Handoff) : Option Grouped.Cut := do
  if a.pc ≠ slide + AdapterCall.batch then none else
    let lens ← AdapterCall.lengths a.args
    let t ← readTotals a.args.mem a.args.totals
    entry lens t

theorem dispatchEq : dispatch = AdapterCall.dispatch := by
  unfold dispatch AdapterCall.dispatch
  rw [entryEq]

def fromMemory (snap : Word → Totals → Memory) (base : Bases)
    (lo count : Word) (caller : Totals) :=
  machine (sliceLengths count) caller fun i t => fetchRow (snap i t) base lo count i

theorem byteCall {m : Memory} {base : Bases} {n : Lengths} {rows : List Row}
    {lo hi tp sp : Word} {caller : Totals} {snapshot : Word → Totals → Memory}
    (backing : Backing m base n rows) (good : validRange n lo hi)
    (input : Represents m tp caller)
    (writes : ∀ i : Word, ∀ u, i.toNat < (hi - lo).toNat →
      LocalWrites m (snapshot i u) base n .carry tp sp)
    {order : List Nat} (perm : order.Perm slots) :
    readTotals m tp = some caller ∧
    ∃ out, BatchPost (sliceLengths (hi - lo)) caller (selection rows lo hi) out ∧
      (countCoreMachine (sliceLengths (hi - lo)) caller (selection rows lo hi)).returns .entry out ∧
      (fromMemory snapshot base lo (hi - lo) caller).returns .entry out ∧
      readTotals (writeFields m tp out.totals order) tp = some out.totals ∧
      ∀ q, ¬(totalsArea tp).contains q → writeFields m tp out.totals order q = m q := by
  unfold fromMemory
  rw [countCoreMachineEq, machineEq]
  exact Grouped.byteCall backing good input writes perm

inductive Calls (base : Bases) (n : Lengths) (tp sp : Word) :
    Memory → List (Word × Word) → Memory → Prop where
  | nil (m : Memory) : Calls base n tp sp m [] m
  | cons {mem final : Memory} {lo hi : Word} {t u : Totals}
      {tail : List (Word × Word)} {order : List Nat}
      {snap : Word → Totals → Memory} :
      validRange n lo hi →
      readTotals mem tp = some t →
      (∀ i : Word, ∀ v, i.toNat < (hi - lo).toNat →
        LocalWrites mem (snap i v) base n .carry tp sp) →
      (fromMemory snap base lo (hi - lo) t).returns .entry ⟨u, hi - lo, 0⟩ →
      List.Perm order slots →
      Calls base n tp sp (writeFields mem tp u order) tail final →
      Calls base n tp sp mem ((lo, hi) :: tail) final

variable {m last : Memory} {base : Bases} {n : Lengths} {tp sp : Word}
  {rows : List Row} {ranges : List (Word × Word)}

theorem sameCalls :
    Calls base n tp sp m ranges last ↔ Grouped.Calls base n tp sp m ranges last := by
  have same : fromMemory = Grouped.fromMemory := by
    unfold fromMemory Grouped.fromMemory
    rw [machineEq]
  constructor
  · intro calls
    induction calls with
    | nil => exact .nil _
    | cons good read writes run perm _ ih =>
      rw [same] at run
      exact .cons good read writes run perm ih
  · intro calls
    induction calls with
    | nil => exact .nil _
    | cons good read writes run perm _ ih =>
      rw [← same] at run
      exact .cons good read writes run perm ih

theorem validMillion (backing : Backing m base (sliceLengths 1000000) rows)
    (valid : ∀ r ∈ rows, r.valid) (initial : Represents m tp blank)
    (sep : Separation base (sliceLengths 1000000) .carry tp sp) :
    ∃ last final,
      Calls base (sliceLengths 1000000) tp sp m measuredRanges last ∧
      readTotals last tp = some final ∧ Backing last base (sliceLengths 1000000) rows ∧
      Exact step blank rows ⟨final, 1000000, 0⟩ ∧
      Sums blank final (fun weight => (rows.map weight).sum) ∧
      NiuePay.Batch.wide final.ch final.cl + NiuePay.Batch.wide final.wh final.wl =
        NiuePay.Batch.wide final.sh final.sl := by
  obtain ⟨last, final, calls, facts⟩ := Grouped.validMillion backing valid initial sep
  exact ⟨last, final, sameCalls.mpr calls, facts⟩

#print axioms sameFast
#print axioms iterationEq
#print axioms machineEq
#print axioms execution
#print axioms dispatchEq
#print axioms byteCall
#print axioms sameCalls
#print axioms validMillion
end NiuePay.A64.Count
