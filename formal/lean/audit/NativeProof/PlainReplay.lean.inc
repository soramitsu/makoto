import PlainUses
import PlainSchedule

/-!
Use one stream of grants and frees for the measured search operands,
the untagged byte execution and physical cleanup. The physical payload
heap is threaded through every call. The projected bucket heap still
uses separate logical allocation names. The captured header and entry
addresses are checked against the common arena during search.
-/
namespace NativeProof.PlainReplay
open Arena (State Event Good)
open ArenaTrace (Groups)
open PlainSchedule (slots)
open PlainTrace (Frame)
open PlainPlan (rows)
open PayloadFixture (bank supply)
open PayloadObserved (empty)
open TableReplay (inputs reports)
open PayloadHistory (replies)
open PayloadCleanup (start close)
open PayloadReplay (observe recorded)
open PayloadRead (inventory)

def Execution (calls : Groups) : Prop :=
  ∃ last steps actual free,
    TableReplay.replay HistoryTable.initial inputs = some reports ∧
    PayloadHistory.run supply 0 (start empty bank) inputs = some (last, steps, replies reports) ∧
    observe steps = recorded ∧
    PlainHistory.run bank supply (slots calls) 0 (start empty empty) inputs =
      some (actual, PlainHistory.moved (slots calls) 0 steps, replies reports) ∧
    close actual = some (free, empty, inventory actual.blocks) ∧
    (∀ i p, GrowHeap.live (actual.blocks i) = some p → free p = none) ∧
    (∀ p, (∀ i, GrowHeap.live (actual.blocks i) ≠ some p) → free p = actual.buckets p)

structure Verified (calls : Groups) (stop : List Event) (fs : List Frame) : Prop where
  signature : ArenaTrace.full calls stop
  byteOwnership : ArenaBytes.allowed ArenaBytes.blank (calls.flatten ++ stop)
  vacant : (calls.flatten ++ stop).foldl ArenaBytes.applyEvent ArenaBytes.blank = ArenaBytes.blank
  execution : Execution calls
  searches : ∀ (i : Nat) (r : PlainPlan.Row), rows[i]? = some r → ∃ (es : List Event) (f : Frame),
    calls[i]? = some es ∧ fs[i]? = some f ∧
    (es.take r.purchases.length).map PlainTrace.charge = r.purchases.map some ∧
    Arena.run Arena.empty ((calls.take i).flatten ++ es.take r.purchases.length) =
      some (slots calls i) ∧ PlainUses.Search (slots calls i) r f
  cleanup : Arena.run (slots calls rows.length) stop = some ⟨50, []⟩

variable {calls : Groups} {stop : List Event} {fs : List Frame}

theorem execute (timed : PlainSchedule.check calls = true) : Execution calls := by
  obtain ⟨last, steps, ran, same, _⟩ := PayloadObserved.full
  obtain ⟨good, schedule⟩ := PlainSchedule.checked timed
  rw [← same] at schedule
  have keys : ∀ x ∈ inputs, HistoryTable.keyOK x.key := by
    unfold HistoryTable.keyOK
    decide +kernel
  obtain ⟨actual, free, result⟩ := PlainHistory.from_empty keys PayloadFixture.ready
    PayloadFixture.unique (fun _ _ => rfl) good ran schedule
  exact ⟨last, steps, actual, free, TableReplay.confirmed, ran, same, result⟩

theorem verify (full : ArenaTrace.full calls stop) (timed : PlainSchedule.check calls = true)
    (used : PlainTrace.check Arena.empty rows calls fs = true) : Verified calls stop fs := by
  obtain ⟨legal, vacant⟩ := ArenaTrace.full_bytes full
  refine ⟨full, legal, vacant, execute timed, ?_, ?_⟩
  · intro i r atRow
    obtain ⟨es, f, mid, events, sample, bought, before, ok, checked⟩ :=
      PlainTrace.reached Arena.initial used atRow
    refine ⟨es, f, events, sample, bought, ?_⟩
    rw [PlainSchedule.same atRow events before]
    exact ⟨before, PlainUses.search ok checked⟩
  · obtain ⟨mid, first, _, done⟩ := Arena.cut Arena.initial full.2.2
    rw [PlainSchedule.last timed first]
    exact done

-- A schedule with no observed C search cells can still exercise the
-- entire physical byte execution from an archived allocation record.
theorem recorded_run : Execution ArenaRecord.calls := execute PlainSchedule.fixture

run_cmd do
  checkNativeProofAxioms ``execute
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``recorded_run

end NativeProof.PlainReplay
