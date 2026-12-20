import LocalCSecondRefusal

/-!
After a second refused insertion, the owner columns and all four
buckets are still zero and the registry is empty. Finish the stdout
line with the actual table reads. Both argument order choices leave
the same public bytes, even after an arbitrary stream prefix.
-/
namespace NativeProof.LocalCSecond.Refusal
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval Inserts matchesFiles)
open LocalCPrepare (Command)
open LocalCReuse (Plan)
open LocalCHash (joinEval joinInserts)
open LocalCLookupIO (seq)
open LocalCReleaseIds (Trace)
open LocalCRecordTail (fourTrace)
open LocalCSnapshot (snapshot snapshotEvents snapshotInserted snapshotBytes snapshotQuiet
  buckets capacities closeRow bucketTrace amountTrace printTrace bytes bytes_append
  rowText statusText writtenBoth)
open LocalStdioEffects (logical)

def full (v : Visible) (rev printRev audit : Bool) (a b : Nat) (key val : List Byte) :=
  seq (body v rev printRev audit a b key val) (snapshot v audit)

def Output (f h : Files) :=
  logical (h 2) = logical (f 2) ++ rowText ∧
  logical (h 3) = logical (f 3) ++ statusText

variable {v : Visible} {m z : Memory} {base a b : Nat} {c : Command} {f g : Files}

theorem snapshotTrace (done : Failed v z base a b c) :
    Trace z (snapshot v false) (snapshot v true) (snapshotEvents z) := by
  unfold snapshot snapshotEvents
  apply Trace.thenDo (printTrace buckets (by decide))
  apply Trace.thenDo
  · apply fourTrace
    exact fun _ idx => bucketTrace done.stat done.table done.owners idx
  apply Trace.thenDo (printTrace capacities (by decide))
  apply Trace.thenDo
  · apply fourTrace
    exact fun _ idx => amountTrace done.stat done.table idx
  apply Trace.thenDo (printTrace closeRow (by decide))
  unfold LocalCSnapshot.blocks
  apply Trace.read done.live
  exact Trace.done

theorem completed (p : Policy) (rev printRev : Bool) (io : matchesFiles f g)
    (call : Call v m base a b c) (ins : c.insert = 1) (fail : c.refused = 1)
    (plan : Plan a b c.key c.val) :
    Inserts v (full v rev printRev false a b c.key c.val)
      (full v rev printRev true a b c.key c.val) ∧
    ∃ z h w es, Failed v z base a b c ∧ matchesFiles h w ∧
      Eval p (full v rev printRev false a b c.key c.val) m f () z h es ∧
      Eval p (full v rev printRev true a b c.key c.val) m g () z w es ∧
      bytes 2 es = rowText ∧ bytes 3 es = statusText ∧ Output f h ∧ Output g w := by
  obtain ⟨add,z,x,y,es,done,same,raw,obs,head,log⟩ := refused p rev printRev io call ins fail plan
  obtain ⟨h,w,left,right,post,_⟩ := snapshotTrace done p x y same
  have line : bytes 2 (es ++ snapshotEvents z) = rowText := by
    rw [bytes_append,head,snapshotBytes]
    rfl
  have report : bytes 3 (es ++ snapshotEvents z) = statusText := by
    rw [bytes_append,log,snapshotQuiet,List.append_nil]
  have added := joinInserts add (snapshotInserted v)
  have reply := writtenBoth added (joinEval obs right) io post (d := 2) (by decide)
  have owner := writtenBoth added (joinEval obs right) io post (d := 3) (by decide)
  rw [line] at reply
  rw [report] at owner
  exact ⟨added,z,h,w,_,done,post,joinEval raw left,joinEval obs right,line,report,
    ⟨reply.1,owner.1⟩,⟨reply.2,owner.2⟩⟩

run_cmd do
  checkNativeProofAxioms ``snapshotTrace
  checkNativeProofAxioms ``completed

end NativeProof.LocalCSecond.Refusal
