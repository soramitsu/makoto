import LocalCSecondRemoveResult
import LocalCSnapshotReply

/-!
Both orders of the report loads produce the same zero request and
zero grant while retaining the actual read order. After
query disposal, stdout takes the zero-attempt branch, skips printing
a request and emits null. The final test short-circuits on !insert.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (used)
open LocalCEvaluation (Inserts Event)
open LocalCRecord (text noneValue discardInserts)
open LocalCReply (status attempts requests absent reply line lineInserted)
open LocalCCleanup (skipOwner)
open LocalCImages (CanOpen)
open LocalCHash (readEvent loadInserts joinInserts)
open LocalCLookupIO (seq)
open LocalCReleaseIds (Trace textEvent)
open LocalCSnapshot (printEvent printTrace gateTrace bytes)
open LocalCPrint (output)

def report (v : Visible) (rev audit : Bool) :=
  seq (LocalCReply.report v audit rev) (noneValue audit)

def stdout (v : Visible) (key : List Byte) (audit : Bool) :=
  seq (line v audit (finalClock key)) (skipOwner v 0)

def statusEvent := Event.output 3 (.formatted (status 0 0))
  (.value (output (status 0 0)).length)

def statusEvents (m : Memory) (rev : Bool) :=
  (if rev then [readEvent m 7040 8,readEvent m 7032 8,statusEvent]
   else [readEvent m 7032 8,readEvent m 7040 8,statusEvent]) ++ [textEvent "null"]

def lineEvents (m : Memory) :=
  ([readEvent m 7032 8,printEvent (attempts 0)] ++
    ([readEvent m 7032 8] ++ ([printEvent reply] ++ [readEvent m 224 4,printEvent absent]))) ++
      [readEvent m 216 8]

variable {v : Visible} {m u z : Memory} {base a b rows r : Nat} {key : List Byte}

theorem finalOpen (key : List Byte) : CanOpen (finalClock key) := by
  have bound : used 0 key ≤ 1 := by unfold used; split <;> decide
  exact ⟨rfl,by simp [finalClock],by simp [finalClock],by change 2 * used 0 key < 2^64;omega⟩

theorem reportInserted (v : Visible) (rev : Bool) :
    Inserts v (report v rev false) (report v rev true) := by
  unfold report
  apply joinInserts
  · cases rev <;> simp only [LocalCReply.report,Bool.false_eq_true,if_false,if_true]
    all_goals exact loadInserts fun _ => loadInserts fun _ => discardInserts _ _ _
  exact discardInserts _ _ _

theorem lineAdded (v : Visible) (key : List Byte) :
    Inserts v (stdout v key false) (stdout v key true) := by
  apply joinInserts (lineInserted v (finalOpen key) (by simp [finalClock]))
  unfold skipOwner
  apply loadInserts
  intro n
  split
  · exact .done
  · exact .stop

theorem reportTrace (rev : Bool) (s : Returned v m u base a b rows r key) :
    Trace u (report v rev false) (report v rev true) (statusEvents u rev) := by
  unfold report statusEvents
  apply Trace.thenDo
  · cases rev <;> simp only [LocalCReply.report,Bool.false_eq_true,if_false,if_true]
    · apply Trace.read s.req
      apply Trace.read s.bucket
      exact Trace.send (.formatted (parts := status 0 0)
        (bs := output (status 0 0)) (by decide) (by decide))
    apply Trace.read s.bucket
    apply Trace.read s.req
    exact Trace.send (.formatted (parts := status 0 0)
      (bs := output (status 0 0)) (by decide) (by decide))
  exact Trace.putText "null" (by simp [text]) (by decide)

theorem lineTrace (s : Result v m z base a key) :
    Trace z (stdout v key false) (stdout v key true) (lineEvents z) := by
  unfold stdout lineEvents
  apply Trace.thenDo
  · unfold line
    apply Trace.thenDo
    · apply Trace.read s.req
      exact printTrace (attempts 0) (by decide)
    apply Trace.thenDo
    · unfold requests
      apply Trace.read s.req
      exact Trace.done
    apply Trace.thenDo (printTrace reply (by decide))
    apply Trace.read s.answer.found
    apply gateTrace (finalOpen key) (by simp [finalClock]) (by decide)
    exact printTrace absent (by decide)
  unfold skipOwner
  apply Trace.read s.flag
  exact Trace.done

theorem statusBytes (m : Memory) (rev : Bool) :
    bytes 3 (statusEvents m rev) = text ",\"request\":0,\"grant\":0,\"error\":false,\"previous\":null" ∧
    bytes 2 (statusEvents m rev) = [] := by
  cases rev <;> exact ⟨rfl,rfl⟩

theorem lineBytes (m : Memory) :
    bytes 2 (lineEvents m) = text "{\"attempts\":0,\"requests\":[],\"reply\":\"ok\",\"previous\":null" ∧
    bytes 3 (lineEvents m) = [] := ⟨rfl,rfl⟩

run_cmd do
  checkNativeProofAxioms ``finalOpen
  checkNativeProofAxioms ``reportInserted
  checkNativeProofAxioms ``lineAdded
  checkNativeProofAxioms ``reportTrace
  checkNativeProofAxioms ``lineTrace
  checkNativeProofAxioms ``statusBytes
  checkNativeProofAxioms ``lineBytes

end NativeProof.LocalCSecond.Remove
