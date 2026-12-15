import GroupedExecution
import RoomLedger

/-!
Connect the new loop reader to the public byte representation. A new
call has 128 bytes for its private writes. Reducing both versions to the
same immutable rows avoids reusing a 112-byte write bound on this image.

Between calls the public API materializes twelve fields in any order.
This relation does not identify the final store PCs of the new machine.
-/
namespace NiuePay.A64.Grouped
open NiuePay.Batch ColumnMemory RecordMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m last : Memory} {base : Bases} {n : Lengths} {rows : List Row}
  {lo hi tp sp : Word} {caller : Totals} {snapshot : Word → Totals → Memory}
  {ranges : List (Word × Word)}

def fromMemory (snap : Word → Totals → Memory) (base : Bases)
    (lo count : Word) (caller : Totals) :=
  machine (sliceLengths count) caller fun i t => fetchRow (snap i t) base lo count i

theorem byteInputs (backing : Backing m base n rows) (good : validRange n lo hi)
    (writes : ∀ i : Word, ∀ u, i.toNat < (hi - lo).toNat →
      LocalWrites m (snapshot i u) base n .carry tp sp) :
    fromMemory snapshot base lo (hi - lo) caller =
      linked (sliceLengths (hi - lo)) caller (selection rows lo hi) := by
  unfold fromMemory linked
  apply congrArg (machine (sliceLengths (hi - lo)) caller)
  funext i u
  exact fetchRow_eq backing good i fun lt => afterWrites backing (writes i u lt)

theorem byteCall (backing : Backing m base n rows) (good : validRange n lo hi)
    (input : Represents m tp caller)
    (writes : ∀ i : Word, ∀ u, i.toNat < (hi - lo).toNat →
      LocalWrites m (snapshot i u) base n .carry tp sp)
    {order : List Nat} (perm : order.Perm slots) :
    readTotals m tp = some caller ∧
    ∃ out, BatchPost (sliceLengths (hi - lo)) caller (selection rows lo hi) out ∧
      (groupedCoreMachine (sliceLengths (hi - lo)) caller (selection rows lo hi)).returns .entry out ∧
      (fromMemory snapshot base lo (hi - lo) caller).returns .entry out ∧
      readTotals (writeFields m tp out.totals order) tp = some out.totals ∧
      ∀ q, ¬(totalsArea tp).contains q → writeFields m tp out.totals order q = m q := by
  rw [byteInputs (caller := caller) backing good writes]
  obtain ⟨out, post, core, code, _⟩ := execution (sliceLengths (hi - lo)) caller
    (selection rows lo hi) (fun _ => sliceSize backing good)
  exact ⟨input.read, out, post, core, code, (orderedWriteback input.toValid m out.totals perm).2⟩

theorem smallerFrame (sep : Separation base n .carry tp sp) :
    Separation base n .pay tp sp := by
  have small : Layout.pay.frameSize ≤ sp.toNat :=
    Nat.le_trans (show Layout.pay.frameSize ≤ Layout.carry.frameSize by decide) sep.frameFit
  refine ⟨sep.totalsFit, small, fun c h => ⟨(sep.separate c h).1, ?_⟩⟩
  have a := frameExact sep.frameFit
  have b := frameExact small
  rcases (sep.separate c h).2 with left | right
  · left
    unfold Region.stop at a b
    change (frameArea .carry sp).base.toNat + 128 = sp.toNat at a
    change (frameArea .pay sp).base.toNat + 112 = sp.toNat at b
    omega
  · right
    rw [b, ← a]
    exact right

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

attribute [local irreducible] linked machine fromMemory Room.linked Room.fromMemory

/-- Preserve each observable record, allowing different private snapshots. -/
theorem sameCalls (backing : Backing m base n rows) (input : Valid tp)
    (sep : Separation base n .carry tp sp) :
    Calls base n tp sp m ranges last ↔ Room.Calls base n tp sp m ranges last := by
  have smaller := smallerFrame sep
  constructor
  · intro calls
    induction calls with
    | nil => exact .nil _
    | @cons mem final lo hi t u tail order snap good read writes run perm _ ih =>
      have stable : ∀ i : Word, ∀ _v : Totals, i.toNat < (hi - lo).toNat →
          LocalWrites mem mem base n .pay tp sp :=
        fun _ _ _ => ⟨smaller, fun _ h => (h rfl).elim⟩
      refine .cons (snap := fun _ _ => mem) (count := hi - lo) ?_ read stable ?_ perm
        (ih (Room.preserveColumns backing input smaller u perm))
      · rw [wrapperGuard, if_pos good]
      · rw [byteInputs backing good writes, sameLinked] at run
        rw [Room.byteInputs (snapshot := fun _ _ => mem) backing good stable]
        exact run
  · intro calls
    induction calls with
    | nil => exact .nil _
    | @cons mem final lo hi count t u tail order snap guard read writes run perm _ ih =>
      rw [wrapperGuard] at guard
      split at guard
      · rename_i good
        cases Option.some.inj guard
        have stable : ∀ i : Word, ∀ _v : Totals, i.toNat < (hi - lo).toNat →
            LocalWrites mem mem base n .carry tp sp :=
          fun _ _ _ => ⟨sep, fun _ h => (h rfl).elim⟩
        refine .cons (snap := fun _ _ => mem) good read stable ?_ perm
          (ih (Room.preserveColumns backing input smaller u perm))
        rw [Room.byteInputs backing good writes] at run
        rw [byteInputs (snapshot := fun _ _ => mem) backing good stable, sameLinked]
        exact run
      · contradiction

theorem million (backing : Backing m base n rows) (size : rows.length = 1000000)
    (initial : Represents m tp blank) (sep : Separation base n .carry tp sp)
    (calls : Calls base n tp sp m measuredRanges last) :
    ∃ final, readTotals last tp = some final ∧ Backing last base n rows ∧
      RoomRuns n rows blank measuredRanges final ∧
      Exact step blank rows ⟨final, n.kind, 0⟩ ∧ (∀ r ∈ rows, r.valid) ∧
      Sums blank final (fun weight => (rows.map weight).sum) ∧
      NiuePay.Batch.wide final.ch final.cl + NiuePay.Batch.wide final.wh final.wl =
        NiuePay.Batch.wide final.sh final.sl :=
  Room.million backing size initial (smallerFrame sep) ((sameCalls backing initial.toValid sep).mp calls)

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
  obtain ⟨last, final, calls, _, read, preserved, _, rowsExact, sums, conserved⟩ :=
    Room.validMillion backing valid initial (smallerFrame sep)
  exact ⟨last, final, (sameCalls backing initial.toValid sep).mpr calls,
    read, preserved, rowsExact, sums, conserved⟩

#print axioms byteInputs
#print axioms byteCall
#print axioms sameCalls
#print axioms million
#print axioms validMillion
end NiuePay.A64.Grouped
