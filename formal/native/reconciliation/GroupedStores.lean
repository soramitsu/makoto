import GroupedReturns
import GroupedTrace

/-!
Bind the last executed edge of the batch to the actual caller stores.
An invalid shape bypasses those stores. A valid empty input uses them.
The reader in the path and at the final row is identical.
-/
namespace NiuePay.A64.Grouped
open NiuePay.Batch ColumnMemory RecordMemory Trace
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {n : Lengths} {caller : Totals} {read : Reader} {out : Outcome Totals}
  {m last : Memory} {tp sp lo hi : Word} {base : Bases} {rows : List Row}
  {snapshot : Word → Totals → Memory}

def Stored (n : Lengths) (caller : Totals) (read : Reader)
    (m : Memory) (tp : Word) (out : Outcome Totals) : Prop :=
  (entry n caller = some (.done out) ∧
    Committed (entryPath n caller) ⟨n,caller,none⟩ m tp out) ∨
  ∃ fast i t r, (machine n caller read).path .entry (.head fast i t) ∧
    read i t = some r ∧ iteration fast n i t r = some (.ret out) ∧
    Committed (rowPath fast n i t r) ⟨n,t,some (i,r)⟩ m tp out

attribute [local irreducible] machine entry iteration entryPath rowPath fromMemory

theorem actualReturn (shape : n.valid) (input : Represents m tp caller)
    (run : (machine n caller read).returns .entry out) :
    Stored n caller read m tp out := by
  rcases lastEdge run with direct | ⟨fast, i, t, r, path, got, done⟩
  · have traced := entryTrace input direct
    rw [if_pos shape] at traced
    exact .inl ⟨direct, traced⟩
  · exact .inr ⟨fast, i, t, r, path, got, done, rowTrace input.toValid done⟩

theorem malformed (shape : ¬n.valid) (input : Represents m tp caller) :
    Bypassed n caller m tp ⟨caller, 0, 7⟩ := by
  have eq : entry n caller = some (.done ⟨caller, 0, 7⟩) := by
    rw [selector, if_neg shape]
  have traced := entryTrace input eq
  rw [if_neg shape] at traced
  exact traced

theorem Stored.bytes (proof : Stored n caller read m tp out) :
    let final := writeFields m tp out.totals slots
    Represents final tp out.totals ∧ readTotals final tp = some out.totals ∧
      Writeback.Outside tp m final := by
  rcases proof with ⟨_, done⟩ | ⟨_, _, _, _, _, _, _, done⟩ <;>
    exact ⟨done.record, done.read, done.outside⟩

/-- The failure and success cases return an actual committed record for
the same prefix as Core, including the effects of the final iteration. -/
theorem physicalCall (backing : Backing m base n rows) (good : validRange n lo hi)
    (input : Represents m tp caller) (sep : Separation base n .carry tp sp)
    (writes : ∀ i : Word, ∀ u, i.toNat < (hi - lo).toNat →
      LocalWrites m (snapshot i u) base n .carry tp sp) :
    ∃ result, BatchPost (sliceLengths (hi - lo)) caller (selection rows lo hi) result ∧
      (groupedCoreMachine (sliceLengths (hi - lo)) caller (selection rows lo hi)).returns .entry result ∧
      (fromMemory snapshot base lo (hi - lo) caller).returns .entry result ∧
      Stored (sliceLengths (hi - lo)) caller
        (fun i t => fetchRow (snapshot i t) base lo (hi - lo) i) m tp result ∧
      let final := writeFields m tp result.totals slots
      readTotals final tp = some result.totals ∧ Writeback.Outside tp m final ∧
      Backing final base n rows := by
  obtain ⟨_, result, post, core, run, _⟩ := byteCall backing good input writes (.refl slots)
  refine ⟨result, post, core, run, ?_⟩
  unfold fromMemory at run
  have stored := actualReturn (sliceShape good) input run
  exact ⟨stored, stored.bytes.2.1, stored.bytes.2.2,
    Room.preserveColumns backing input.toValid (smallerFrame sep) result.totals (.refl slots)⟩

/-- Every accepted slice of the measured million-row trace reaches the
store bank with its own CPU and leaves the next slice's starting bytes. -/
theorem physicalMillion (backing : Backing m base n rows)
    (size : rows.length = 1000000) (initial : Represents m tp blank)
    (sep : Separation base n .carry tp sp)
    (calls : Calls base n tp sp m measuredRanges last) :
    Observed Stored base n tp sp m measuredRanges last ∧
    ∃ final, readTotals last tp = some final ∧ Backing last base n rows ∧
      RoomRuns n rows blank measuredRanges final ∧
      Exact step blank rows ⟨final, n.kind, 0⟩ ∧ (∀ r ∈ rows, r.valid) ∧
      Sums blank final (fun weight => (rows.map weight).sum) ∧
      NiuePay.Batch.wide final.ch final.cl + NiuePay.Batch.wide final.wh final.wl =
        NiuePay.Batch.wide final.sh final.sl :=
  ⟨everyCall (test := Stored) (fun shape input run => actualReturn shape input run) initial calls,
    million backing size initial sep calls⟩

/-- All valid rows suffice to construct the chain. A successful run and
a separate bound on any of the five wide totals are not premises. -/
theorem storedMillion (backing : Backing m base (sliceLengths 1000000) rows)
    (valid : ∀ r ∈ rows, r.valid) (initial : Represents m tp blank)
    (sep : Separation base (sliceLengths 1000000) .carry tp sp) :
    ∃ last final, Calls base (sliceLengths 1000000) tp sp m measuredRanges last ∧
      Observed Stored base (sliceLengths 1000000) tp sp m measuredRanges last ∧
      readTotals last tp = some final ∧ Backing last base (sliceLengths 1000000) rows ∧
      Exact step blank rows ⟨final, 1000000, 0⟩ ∧
      Sums blank final (fun weight => (rows.map weight).sum) ∧
      NiuePay.Batch.wide final.ch final.cl + NiuePay.Batch.wide final.wh final.wl =
        NiuePay.Batch.wide final.sh final.sl := by
  obtain ⟨last, final, calls, results⟩ := validMillion backing valid initial sep
  exact ⟨last, final, calls, (physicalMillion backing backing.size initial sep calls).1, results⟩

#print axioms storedMillion
#print axioms actualReturn
#print axioms malformed
#print axioms Stored.bytes
#print axioms physicalCall
#print axioms physicalMillion
end NiuePay.A64.Grouped
