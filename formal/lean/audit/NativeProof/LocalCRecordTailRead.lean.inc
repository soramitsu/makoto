import LocalCSnapshotRead
import LocalCReleaseIdsTrace

/-!
Exact public events for each of the two snapshots. A visit retains
the entire 24-byte descriptor read and both executions use the same
decoded value. The event lists preserve the order of the four visits.
-/
namespace NativeProof.LocalCRecordTail
open LocalCFrame (Memory Visible)
open LocalCPrepare (Static)
open LocalCTableInit (Zero zeroReadable)
open LocalCEntry (cell zeroPart zeroImage)
open LocalCEvaluation (Event)
open LocalCCandidate (Fields)
open LocalCRecord (Code decode)
open LocalCSnapshot (visit four)
open LocalCHash (readEffect readEvent)
open LocalCReleaseIds (Trace)

variable {v : Visible} {m : Memory} {i : Nat} {es : List Event} {k l : Fields → Code}

theorem visitTrace (s : Static v m) (zero : Zero m 64 96) (idx : i < 4)
    (rest : Trace m (k ⟨0,0,0⟩) (l ⟨0,0,0⟩) es) :
    Trace m (visit v i k) (visit v i l) (readEvent m (cell i) 24 :: es) := by
  have copied : decode (readEffect m (cell i) 24).reads = ⟨0,0,0⟩ :=
    (LocalCRecord.fields m (cell i)).trans (zeroImage zero idx)
  have empty : Zero m (cell i) 24 :=
    zeroPart zero (by unfold cell; omega) (by unfold cell; omega)
  apply Trace.fetch (k := fun xs => k (decode xs)) (l := fun xs => l (decode xs))
    (s.pub (a := cell i) (n := 24) (by unfold cell; omega)) (zeroReadable empty)
  rw [copied]
  exact rest

def events (body : Nat → List Event) : List Event :=
  body 0 ++ (body 1 ++ (body 2 ++ body 3))

theorem fourTrace {a b : Nat → Code} {e : Nat → List Event}
    (body : ∀ i, i < 4 → Trace m (a i) (b i) (e i)) :
    Trace m (four a) (four b) (events e) :=
  Trace.thenDo (body 0 (by decide)) (Trace.thenDo (body 1 (by decide))
    (Trace.thenDo (body 2 (by decide)) (body 3 (by decide))))

run_cmd do
  checkNativeProofAxioms ``visitTrace
  checkNativeProofAxioms ``fourTrace

end NativeProof.LocalCRecordTail
