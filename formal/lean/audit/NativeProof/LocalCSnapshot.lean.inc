import LocalCSnapshotRead
import LocalCSnapshotPrint
import LocalCCleanupOutcome
import LocalCRecordTailRead

/-!
The first refusal leaves every bucket empty. Retain the length and
capacity reads from the owner, with the second reached only on equality.
The local copy of the descriptor determines the claim branch, the null
check and the inner loop guard. The capacity loop reads the table again.
The last load decides whether the live-block loop has work to do.
Branches that would need a live bucket, entry or block stop here.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Inserts Event)
open LocalCPrepare (Static zeroWord)
open LocalCTableInit (Zero)
open LocalCEntry (cell chain zeroPart)
open LocalCHash (load loadInserts readEvent)
open LocalCTest (word)
open LocalCLookupIO (seq)
open LocalCRecord (Code Runs retainSeq)
open LocalCReply (stdout sent)
open LocalCReleaseIds (Trace)
open LocalCRecordTail (events visitTrace fourTrace)
open LocalCCleanup (Outcome)

def array (audit : Bool) (i len : Nat) : Code :=
  let brackets := seq (put audit 91) (if 0 < len then .stop else put audit 93)
  if i = 0 then brackets else seq (put audit 44) brackets

def bucket (v : Visible) (audit : Bool) (i : Nat) :=
  visit v i fun c =>
    load v (chain i + 8) 8 fun len =>
      if c.len = len then
        load v (chain i + 16) 8 fun cap =>
          if c.cap = cap then
            if c.cap ≠ 0 then .stop else
              if c.ptr = 0 then array audit i c.len else .stop
          else .stop
      else .stop

def amount (v : Visible) (audit : Bool) (i : Nat) :=
  load v (cell i + 16) 8 fun cap => stdout audit (capacity i cap)

def blocks (v : Visible) : Code :=
  load v 864 8 fun live => if 0 < live then .stop else .done ()

def snapshot (v : Visible) (audit : Bool) :=
  seq (stdout audit buckets) (seq (four (bucket v audit))
    (seq (stdout audit capacities) (seq (four (amount v audit))
      (seq (stdout audit closeRow) (blocks v)))))

def arrayEvents (i : Nat) :=
  if i = 0 then [putEvent 91,putEvent 93] else [putEvent 44,putEvent 91,putEvent 93]

def bucketEvents (m : Memory) (i : Nat) :=
  readEvent m (cell i) 24 :: readEvent m (chain i + 8) 8 ::
    readEvent m (chain i + 16) 8 :: arrayEvents i

def amountEvents (m : Memory) (i : Nat) :=
  [readEvent m (cell i + 16) 8,printEvent (capacity i 0)]

def snapshotEvents (m : Memory) : List Event :=
  [printEvent buckets] ++ (events (bucketEvents m) ++
    ([printEvent capacities] ++ (events (amountEvents m) ++
      ([printEvent closeRow] ++ [readEvent m 864 8]))))

variable {v : Visible} {m : Memory} {i : Nat} {key val : List Byte}

theorem arrayInserts (i len : Nat) :
    Inserts v (array false i len) (array true i len) := by
  have brackets : Inserts v
      (seq (put false 91) (if 0 < len then .stop else put false 93))
      (seq (put true 91) (if 0 < len then .stop else put true 93)) := by
    apply retainSeq (putInserts _)
    split
    · exact .stop
    · exact putInserts _
  unfold array
  dsimp only
  split
  · exact brackets
  · exact retainSeq (putInserts _) brackets

theorem arrayTrace (i : Nat) :
    Trace m (array false i 0) (array true i 0) (arrayEvents i) := by
  unfold array arrayEvents
  dsimp only
  split
  · exact Trace.thenDo (putTrace 91) (putTrace 93)
  · exact Trace.thenDo (putTrace 44) (Trace.thenDo (putTrace 91) (putTrace 93))

theorem bucketInserts (i : Nat) :
    Inserts v (bucket v false i) (bucket v true i) := by
  unfold bucket
  apply visitInserts
  intro c
  apply loadInserts
  intro len
  split
  · apply loadInserts
    intro cap
    split
    · split
      · exact .stop
      · split
        · exact arrayInserts _ _
        · exact .stop
    · exact .stop
  · exact .stop

theorem bucketTrace (s : Static v m) (table : Zero m 64 96) (owners : Zero m 256 608)
    (idx : i < 4) :
    Trace m (bucket v false i) (bucket v true i) (bucketEvents m i) := by
  have owner (off : Nat) (bound : off ≤ 16) : word v m (chain i + off) 8 = some 0 :=
    zeroWord (s.pub (by unfold chain; omega))
      (zeroPart owners (by unfold chain; omega) (by unfold chain; omega))
  unfold bucket bucketEvents
  apply visitTrace s table idx
  apply Trace.read (owner 8 (by decide))
  simp only [ite_true]
  apply Trace.read (owner 16 (by decide))
  exact arrayTrace i

theorem amountTrace (s : Static v m) (table : Zero m 64 96) (idx : i < 4) :
    Trace m (amount v false i) (amount v true i) (amountEvents m i) := by
  have got : word v m (cell i + 16) 8 = some 0 :=
    zeroWord (s.pub (by unfold cell; omega))
      (zeroPart table (by unfold cell; omega) (by unfold cell; omega))
  unfold amount amountEvents
  apply Trace.read got
  exact capacityTrace i

theorem blocksInserts (v : Visible) : Inserts v (blocks v) (blocks v) := by
  unfold blocks
  apply loadInserts
  intro live
  split
  · exact .stop
  · exact .done

theorem snapshotInserted (v : Visible) : Inserts v (snapshot v false) (snapshot v true) := by
  apply retainSeq (sent _)
  apply retainSeq (fourInserts (fun i _ => bucketInserts i))
  apply retainSeq (sent _)
  apply retainSeq
  · apply fourInserts
    intro i _
    unfold amount
    exact loadInserts (fun _ => sent _)
  exact retainSeq (sent _) (blocksInserts v)

theorem snapshotTrace (s : Static v m) (done : Outcome v m key val) :
    Trace m (snapshot v false) (snapshot v true) (snapshotEvents m) := by
  unfold snapshot snapshotEvents
  apply Trace.thenDo (printTrace buckets (by decide))
  apply Trace.thenDo
  · apply fourTrace
    exact fun _ idx => bucketTrace s done.table done.owners idx
  apply Trace.thenDo (printTrace capacities (by decide))
  apply Trace.thenDo
  · apply fourTrace
    exact fun _ idx => amountTrace s done.table idx
  apply Trace.thenDo (printTrace closeRow (by decide))
  unfold blocks
  apply Trace.read done.live
  exact Trace.done

theorem snapshotOK (s : Static v m) (done : Outcome v m key val) :
    Inserts v (snapshot v false) (snapshot v true) ∧
    Runs m (snapshot v false) (snapshot v true) :=
  ⟨snapshotInserted v,(snapshotTrace s done).runs⟩

run_cmd do
  checkNativeProofAxioms ``arrayInserts
  checkNativeProofAxioms ``arrayTrace
  checkNativeProofAxioms ``bucketInserts
  checkNativeProofAxioms ``bucketTrace
  checkNativeProofAxioms ``amountTrace
  checkNativeProofAxioms ``blocksInserts
  checkNativeProofAxioms ``snapshotInserted
  checkNativeProofAxioms ``snapshotTrace
  checkNativeProofAxioms ``snapshotOK

end NativeProof.LocalCSnapshot
