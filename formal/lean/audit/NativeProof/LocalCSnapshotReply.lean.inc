import LocalCSnapshotOutput
import LocalCErrorReply

/-!
The six public stdio calls from record_reply through the last null.
Record every retained memory load, including the three request reads
in the stdout prefix. The clocks of the two inserted guards refer to
the actual cleanup outcome. Their private data add no public events.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Event matchesFiles)
open LocalCRecord (Code text number noneValue)
open LocalCReply (gate absentBranch stdout attempts requests absent)
open LocalCCleanup (Outcome errorStatus errorText errorReport errorLine errorReply errorOrder skipOwner)
open LocalCPrepare (count used)
open LocalCTransferLog (Clock)
open LocalCImages (CanOpen textOut)
open LocalCGuardLog (guardSafe guardParts)
open LocalCLookupIO (appendEval)
open LocalCHash (readEvent)
open LocalCPrint (output)
open LocalCReleaseIds (Trace textEvent)

def replyClock (key val : List Byte) : Clock :=
  ⟨1,count key val+count key val,false,false⟩

def statusEvent := Event.output 3 (.formatted (errorStatus 48 0))
  (.value (output (errorStatus 48 0)).length)

def lineEvents (m : Memory) :=
  [readEvent m 7032 8,printEvent (attempts 48)] ++
  ([readEvent m 7032 8,readEvent m 7032 8,printEvent (number 48)] ++
  ([printEvent errorText] ++ [readEvent m 224 4,printEvent absent,readEvent m 216 8]))

def replyEvents (m : Memory) :=
  [readEvent m 7032 8,readEvent m 7040 8,statusEvent] ++
    ([textEvent "null"] ++ (readEvent m 216 8 :: lineEvents m))

variable {v : Visible} {m : Memory} {key val : List Byte}
  {c : Clock} {site : Nat} {q r : Code} {es : List Event}

theorem replyOpen (key val : List Byte) : CanOpen (replyClock key val) := by
  have bound : count key val ≤ 2 := by
    unfold count used
    split <;> split <;> decide
  exact ⟨rfl,by simp [replyClock],by simp [replyClock],
    by change count key val+count key val < 2^64; omega⟩

theorem gateTrace (live : CanOpen c) (row : c.row ≤ 35) (num : site < 2^32)
    (next : Trace m q r es) :
    Trace m (gate false c site false q) (gate true c site false r) es := by
  intro p f g io
  let log := textOut p g (guardParts c site 0)
  have keep : matchesFiles f log := by
    intro i hi
    have ne : i ≠ 4 := by omega
    simp only [log,textOut,LocalCHex.emit,LocalCEvaluation.put,if_neg ne,io i hi]
  have safe := guardSafe (fun _ => true) p m g live row num (x := 0) (.inl rfl)
  obtain ⟨t,w,raw,seen,same,unchanged⟩ := next p f log keep
  exact ⟨t,w,raw,appendEval (k := absentBranch r) safe.run seen,same,unchanged⟩

theorem reportTrace (done : Outcome v m key val) :
    Trace m (errorReport v false false) (errorReport v true false)
      [readEvent m 7032 8,readEvent m 7040 8,statusEvent] := by
  simp only [errorReport,Bool.false_eq_true,if_false]
  apply Trace.read done.request
  apply Trace.read done.bucket
  exact Trace.send (.formatted (parts := errorStatus 48 0)
    (bs := output (errorStatus 48 0)) (by decide) (by decide))

theorem lineTrace (done : Outcome v m key val) (live : CanOpen c) (row : c.row ≤ 35) :
    Trace m (errorLine v false c) (errorLine v true c) (lineEvents m) := by
  unfold errorLine lineEvents
  apply Trace.thenDo
  · apply Trace.read done.request
    exact printTrace (attempts 48) (by decide)
  apply Trace.thenDo
  · unfold requests
    apply Trace.read done.request
    simp only [if_neg (by decide : 48 ≠ 0)]
    apply Trace.read done.request
    exact printTrace (number 48) (by decide)
  apply Trace.thenDo (printTrace errorText (by decide))
  apply Trace.read done.lookup.found
  apply gateTrace live row (by decide)
  have endRun : Trace m (skipOwner v 1) (skipOwner v 1) [readEvent m 216 8] := by
    unfold skipOwner
    apply Trace.read done.flag
    exact Trace.done
  exact Trace.thenDo (printTrace absent (by decide)) endRun

theorem replyTrace (done : Outcome v m key val) :
    Trace m (errorReply v false (replyClock key val)) (errorReply v true (replyClock key val))
      (replyEvents m) := by
  unfold errorReply errorOrder replyEvents
  apply Trace.thenDo (reportTrace done)
  apply Trace.thenDo (Trace.putText "null" (by simp [text]) (by decide))
  apply Trace.read done.flag
  have now := replyOpen key val
  exact gateTrace now (by simp [replyClock]) (by decide)
    (lineTrace done now (by simp [replyClock]))

def rowText := text
  "{\"attempts\":1,\"requests\":[48],\"reply\":\"error\",\"previous\":null,\"buckets\":[[],[],[],[]],\"capacity\":[0,0,0,0]}\n"

def statusText := text ",\"request\":48,\"grant\":0,\"error\":true,\"previous\":null"

theorem lineBytes (m : Memory) : bytes 2 (replyEvents m ++ snapshotEvents m) = rowText := by
  rw [bytes_append,snapshotBytes]
  rfl

theorem statusBytes (m : Memory) : bytes 3 (replyEvents m ++ snapshotEvents m) = statusText := by
  rw [bytes_append,snapshotQuiet,List.append_nil]
  rfl

run_cmd do
  checkNativeProofAxioms ``replyOpen
  checkNativeProofAxioms ``gateTrace
  checkNativeProofAxioms ``reportTrace
  checkNativeProofAxioms ``lineTrace
  checkNativeProofAxioms ``replyTrace
  checkNativeProofAxioms ``lineBytes
  checkNativeProofAxioms ``statusBytes

end NativeProof.LocalCSnapshot
