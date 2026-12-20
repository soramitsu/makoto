import LocalCRecordTailRead
import LocalCSnapshotBytes

/-!
The tail of record_snapshot after the drop count is reset. Each loop
copies a fresh descriptor. The length controls the owner loop and the
capacity controls find. Both nonempty branches stop in this fragment.
The proof derives that neither is reached from the table bytes.
-/
namespace NativeProof.LocalCRecordTail
open LocalCFrame (Memory Visible)
open LocalCPrepare (Static)
open LocalCTableInit (Zero)
open LocalCEntry (cell)
open LocalCEvaluation (Event Inserts)
open LocalCLookupIO (seq)
open LocalCRecord (Code Runs discardInserts retainSeq text)
open LocalCSnapshotIO (char puts charInserts putsInserts)
open LocalCSnapshot (visit visitInserts four fourInserts)
open LocalCHash (readEvent)
open LocalCReleaseIds (Trace charEvent idEvent textEvent)

def bucket (v : Visible) (audit : Bool) (i : Nat) : Code :=
  visit v i fun c =>
    let body := seq (char audit 91) (if 0 < c.len then .stop else char audit 93)
    if i = 0 then body else seq (char audit 44) body

def storage (v : Visible) (audit : Bool) (i : Nat) : Code :=
  visit v i fun c =>
    if c.cap = 0 then LocalCRecord.print audit (pair (i == 0) 0) else .stop

def tail (v : Visible) (audit : Bool) : Code :=
  seq (puts audit ",\"buckets\":[")
    (seq (four (bucket v audit))
      (seq (puts audit "],\"storage\":[")
        (seq (four (storage v audit)) (puts audit "]}\n"))))

variable {v : Visible} {m : Memory} {i : Nat}

theorem bucketInserts (v : Visible) (i : Nat) :
    Inserts v (bucket v false i) (bucket v true i) := by
  apply visitInserts
  intro c
  have body : Inserts v
      (seq (char false 91) (if 0 < c.len then .stop else char false 93))
      (seq (char true 91) (if 0 < c.len then .stop else char true 93)) := by
    apply retainSeq (charInserts _)
    split
    · exact .stop
    · exact charInserts _
  by_cases first : i = 0
  · simp only [if_pos first]
    exact body
  · simp only [if_neg first]
    exact retainSeq (charInserts _) body

theorem storageInserts (v : Visible) (i : Nat) :
    Inserts v (storage v false i) (storage v true i) := by
  apply visitInserts
  intro c
  split
  · exact discardInserts ..
  · exact .stop

theorem tailInserts (v : Visible) : Inserts v (tail v false) (tail v true) :=
  retainSeq (putsInserts _)
    (retainSeq (fourInserts fun i _ => bucketInserts v i)
      (retainSeq (putsInserts _)
        (retainSeq (fourInserts fun i _ => storageInserts v i) (putsInserts _))))

def bucketEvents (m : Memory) (i : Nat) : List Event :=
  readEvent m (cell i) 24 ::
    ((if i = 0 then [] else [charEvent 44]) ++ [charEvent 91,charEvent 93])

def storageEvents (m : Memory) (i : Nat) : List Event :=
  [readEvent m (cell i) 24,idEvent (i == 0) 0]

theorem bucketTrace (s : Static v m) (zero : Zero m 64 96) (idx : i < 4) :
    Trace m (bucket v false i) (bucket v true i) (bucketEvents m i) := by
  apply visitTrace s zero idx
  have body := Trace.thenDo (Trace.putChar (m := m) 91) (Trace.putChar 93)
  by_cases first : i = 0
  · simp only [if_pos first]
    exact body
  · simp only [if_neg first]
    exact Trace.thenDo (Trace.putChar 44) body

theorem storageTrace (s : Static v m) (zero : Zero m 64 96) (idx : i < 4) :
    Trace m (storage v false i) (storage v true i) (storageEvents m i) := by
  apply visitTrace s zero idx
  exact Trace.number (i == 0) 0 (by decide)

def tailEvents (m : Memory) : List Event :=
  [textEvent ",\"buckets\":["] ++ (events (bucketEvents m) ++
    ([textEvent "],\"storage\":["] ++ (events (storageEvents m) ++ [textEvent "]}\n"])))

theorem tailTrace (s : Static v m) (zero : Zero m 64 96) :
    Trace m (tail v false) (tail v true) (tailEvents m) :=
  Trace.thenDo (Trace.putText ",\"buckets\":[" (by simp [text]) (by decide))
    (Trace.thenDo (fourTrace fun _ idx => bucketTrace s zero idx)
      (Trace.thenDo (Trace.putText "],\"storage\":[" (by simp [text]) (by decide))
        (Trace.thenDo (fourTrace fun _ idx => storageTrace s zero idx)
          (Trace.putText "]}\n" (by simp [text]) (by decide)))))

theorem tailAccesses (m : Memory) :
    let reads : List LocalCFrame.Action :=
      [.load 64 24,.load 88 24,.load 112 24,.load 136 24]
    (tailEvents m).filterMap (fun e =>
      match e with
      | .access a _ => some a
      | .output _ _ _ => none) = reads ++ reads ∧
    (tailEvents m).length = 26 := by
  exact ⟨rfl,rfl⟩

theorem tailStderr (m : Memory) :
    LocalCSnapshot.bytes 3 (tailEvents m) =
      text ",\"buckets\":[[],[],[],[]],\"storage\":[0,0,0,0]}\n" := by
  rfl

theorem tailStdout (m : Memory) : LocalCSnapshot.bytes 2 (tailEvents m) = [] := by
  rfl

theorem tailOK (s : Static v m) (zero : Zero m 64 96) :
    Inserts v (tail v false) (tail v true) ∧ Runs m (tail v false) (tail v true) :=
  ⟨tailInserts v,(tailTrace s zero).runs⟩

run_cmd do
  checkNativeProofAxioms ``bucketInserts
  checkNativeProofAxioms ``storageInserts
  checkNativeProofAxioms ``tailInserts
  checkNativeProofAxioms ``bucketTrace
  checkNativeProofAxioms ``storageTrace
  checkNativeProofAxioms ``tailTrace
  checkNativeProofAxioms ``tailAccesses
  checkNativeProofAxioms ``tailStderr
  checkNativeProofAxioms ``tailStdout
  checkNativeProofAxioms ``tailOK

end NativeProof.LocalCRecordTail
