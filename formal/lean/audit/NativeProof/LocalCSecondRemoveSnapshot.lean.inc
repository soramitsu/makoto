import LocalCSecondRemove

/-!
The missed removal has no occupied bucket or live allocation. Reuse
the original snapshot code and prove the stdout line and the suffix
of record_reply on both streams, including arbitrary prior contents.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval Inserts matchesFiles)
open LocalCRecord (text)
open LocalCReuse (Plan)
open LocalCHash (joinEval joinInserts)
open LocalCLookupIO (seq)
open LocalCReleaseIds (Trace)
open LocalCRecordTail (fourTrace)
open LocalCSnapshot (snapshot snapshotEvents snapshotInserted snapshotBytes snapshotQuiet
  buckets capacities closeRow blocks bucketTrace amountTrace printTrace bytes bytes_append writtenBoth)
open LocalStdioEffects (logical)

def full (v : Visible) (key : List Byte) (rev printRev audit : Bool) :=
  seq (program v key rev printRev audit) (snapshot v audit)

def rowText :=
  text "{\"attempts\":0,\"requests\":[],\"reply\":\"ok\",\"previous\":null,\"buckets\":[[],[],[],[]],\"capacity\":[0,0,0,0]}\n"

def Output (f h : Files) :=
  logical (h 2) = logical (f 2) ++ rowText ∧
  logical (h 3) = logical (f 3) ++ statusText

variable {v : Visible} {m z : Memory} {base a b rows r : Nat} {key : List Byte}
  {f g : Files}

theorem snapshotTrace (s : Result v m z base a key) :
    Trace z (snapshot v false) (snapshot v true) (snapshotEvents z) := by
  unfold snapshot snapshotEvents
  apply Trace.thenDo (printTrace buckets (by decide))
  apply Trace.thenDo
  · apply fourTrace
    exact fun _ idx => bucketTrace s.stat s.table s.owners idx
  apply Trace.thenDo (printTrace capacities (by decide))
  apply Trace.thenDo
  · apply fourTrace
    exact fun _ idx => amountTrace s.stat s.table idx
  apply Trace.thenDo (printTrace closeRow (by decide))
  unfold blocks
  apply Trace.read s.live
  exact Trace.done

theorem completed (p : Policy) (rev printRev : Bool) (io : matchesFiles f g)
    (entry : Call v m base a b ⟨rows,0,r,key,[]⟩) (plan : Plan a b key []) :
    Inserts v (full v key rev printRev false) (full v key rev printRev true) ∧
      ∃ z h w es, Result v m z base a key ∧ matchesFiles h w ∧
        Eval p (full v key rev printRev false) m f () z h es ∧
        Eval p (full v key rev printRev true) m g () z w es ∧
        bytes 2 es = rowText ∧ bytes 3 es = statusText ∧ Output f h ∧ Output g w := by
  obtain ⟨add,t,x,y,es,done,same,raw,obs,head,log⟩ := emitted p rev printRev io entry plan
  obtain ⟨h,w,left,right,post,_⟩ := snapshotTrace done p x y same
  have line : bytes 2 (es ++ snapshotEvents t) = rowText := by
    rw [bytes_append,head,snapshotBytes]
    rfl
  have status : bytes 3 (es ++ snapshotEvents t) = statusText := by
    rw [bytes_append,log,snapshotQuiet,List.append_nil]
  have ins := joinInserts add (snapshotInserted v)
  have both := writtenBoth ins (joinEval obs right) io post (d := 2) (by decide)
  have other := writtenBoth ins (joinEval obs right) io post (d := 3) (by decide)
  rw [line] at both
  rw [status] at other
  exact ⟨ins,t,h,w,_,done,post,joinEval raw left,joinEval obs right,line,status,
    ⟨both.1,other.1⟩,⟨both.2,other.2⟩⟩

run_cmd do
  checkNativeProofAxioms ``snapshotTrace
  checkNativeProofAxioms ``completed

end NativeProof.LocalCSecond.Remove
