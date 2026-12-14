import RoomExecution

/-!
Apply the linked batch theorem to a caller's columns and accumulator.
Snapshots are allowed to change in the private frame and totals record.
Between calls the API materializes the returned record, in any field order.
This is not an instruction-by-instruction derivation of physical RAM writes.
-/
namespace NiuePay.A64.Room
open NiuePay.Batch ColumnMemory RecordMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

def fromMemory (snapshot : Word → Totals → Memory) (base : Bases)
    (lo count : Word) (caller : Totals) :=
  machine (sliceLengths count) caller fun i t => fetchRow (snapshot i t) base lo count i

variable {m : Memory} {base : Bases} {n : Lengths} {rows : List Row}
  {lo hi tp sp : Word} {caller : Totals} {snapshot : Word → Totals → Memory}

-- Both batch functions reserve the same 112-byte frame. The layout
-- parameter of LocalWrites is used only for the size of this region.
theorem byteInputs (backing : Backing m base n rows) (good : validRange n lo hi)
    (writes : ∀ i : Word, ∀ u, i.toNat < (hi - lo).toNat →
      LocalWrites m (snapshot i u) base n .pay tp sp) :
    fromMemory snapshot base lo (hi - lo) caller =
      linked (sliceLengths (hi - lo)) caller (selection rows lo hi) := by
  unfold fromMemory linked
  apply congrArg (machine (sliceLengths (hi - lo)) caller)
  funext i u
  exact fetchRow_eq backing good i fun lt => afterWrites backing (writes i u lt)

theorem preserveColumns (backing : Backing m base n rows) (valid : Valid tp)
    (sep : Separation base n .pay tp sp) (t : Totals)
    {order : List Nat} (perm : order.Perm slots) :
    Backing (writeFields m tp t order) base n rows := by
  apply afterWrites backing (layout := .pay) (totals := tp) (sp := sp)
  refine ⟨sep, ?_⟩
  intro q changed
  exact .inl (Classical.byContradiction fun outside =>
    changed ((orderedWriteback valid m t perm).2.2 q outside))

/-- The same outcome fixes every field and every byte on success and on
partial refusal. Even the first failing row is present in the input model. -/
theorem byteCall (backing : Backing m base n rows) (good : validRange n lo hi)
    (input : Represents m tp caller)
    (writes : ∀ i : Word, ∀ u, i.toNat < (hi - lo).toNat →
      LocalWrites m (snapshot i u) base n .pay tp sp)
    {order : List Nat} (perm : order.Perm slots) :
    readTotals m tp = some caller ∧
    ∃ out, BatchPost (sliceLengths (hi - lo)) caller (selection rows lo hi) out ∧
      (roomCoreMachine (sliceLengths (hi - lo)) caller (selection rows lo hi)).returns .entry out ∧
      (fromMemory snapshot base lo (hi - lo) caller).returns .entry out ∧
      readTotals (writeFields m tp out.totals order) tp = some out.totals ∧
      ∀ q, ¬(totalsArea tp).contains q → writeFields m tp out.totals order q = m q := by
  rw [byteInputs (caller := caller) backing good writes]
  obtain ⟨out, post, core, code, _⟩ := execution (sliceLengths (hi - lo)) caller (selection rows lo hi) (fun _ => sliceSize backing good)
  exact ⟨input.read, out, post, core, code, (orderedWriteback input.toValid m out.totals perm).2⟩

/-- Each call reads the bytes left by the preceding one. The selected mode
is local to that call. Both the initial record and all rows can be nonzero. -/
inductive Calls (base : Bases) (n : Lengths) (tp sp : Word) :
    Memory → List (Word × Word) → Memory → Prop where
  | nil (m : Memory) : Calls base n tp sp m [] m
  | cons {mem final : Memory} {lo hi count : Word} {t u : Totals}
      {tail : List (Word × Word)} {order : List Nat}
      {snap : Word → Totals → Memory} :
      wrapper n lo hi = some count →
      readTotals mem tp = some t →
      (∀ i : Word, ∀ v, i.toNat < count.toNat → LocalWrites mem (snap i v) base n .pay tp sp) →
      (fromMemory snap base lo count t).returns .entry ⟨u, hi - lo, 0⟩ →
      List.Perm order slots →
      Calls base n tp sp (writeFields mem tp u order) tail final →
      Calls base n tp sp mem ((lo, hi) :: tail) final

attribute [local irreducible] linked machine fromMemory entry iteration roomCoreMachine
theorem transferCalls {last : Memory} {ranges : List (Word × Word)}
    (backing : Backing m base n rows) (input : Represents m tp caller)
    (sep : Separation base n .pay tp sp)
    (calls : Calls base n tp sp m ranges last) :
    ∃ final, Represents last tp final ∧ Backing last base n rows ∧
      RoomRuns n rows caller ranges final := by
  induction calls generalizing caller with
  | nil => exact ⟨caller, input, backing, .nil _⟩
  | @cons mem last lo hi count t u tail order snap guard read writes run perm _ ih =>
    rw [input.read] at read
    have equal : t = caller := (Option.some.inj read).symm
    subst t
    have check := guard
    rw [wrapperGuard] at check
    split at check
    · rename_i good
      cases Option.some.inj check
      rw [byteInputs (caller := caller) backing good writes] at run
      obtain ⟨out, _, core, _, unique⟩ := execution (sliceLengths (hi - lo)) caller (selection rows lo hi) (fun _ => sliceSize backing good)
      rw [unique ⟨u, hi - lo, 0⟩ (.inr run)] at core
      have next := preserveColumns backing input.toValid sep u perm
      have record := (orderedWriteback input.toValid mem u perm).1
      obtain ⟨final, rep, result, rest⟩ := ih next record
      have picked : selection rows lo hi = (rows.drop lo.toNat).take (hi - lo).toNat := by
        rw [selection, BitVec.toNat_sub_of_le (BitVec.le_def.mpr good.1)]
      rw [picked] at core
      exact ⟨final, rep, result, .cons guard core rest⟩
    · contradiction

theorem million {last : Memory} (backing : Backing m base n rows)
    (size : rows.length = 1000000) (initial : Represents m tp blank)
    (sep : Separation base n .pay tp sp)
    (calls : Calls base n tp sp m measuredRanges last) :
    ∃ final, readTotals last tp = some final ∧ Backing last base n rows ∧
      RoomRuns n rows blank measuredRanges final ∧
      Exact step blank rows ⟨final, n.kind, 0⟩ ∧ (∀ r ∈ rows, r.valid) ∧
      Sums blank final (fun weight => (rows.map weight).sum) ∧
      NiuePay.Batch.wide final.ch final.cl + NiuePay.Batch.wide final.wh final.wl =
        NiuePay.Batch.wide final.sh final.sl := by
  obtain ⟨final, rep, preserved, core⟩ := transferCalls backing initial sep calls
  exact ⟨final, rep.read, preserved, core, (roomMillion backing.size size core).2⟩

#print axioms byteInputs
#print axioms byteCall
#print axioms preserveColumns
#print axioms transferCalls
#print axioms million
end NiuePay.A64.Room
