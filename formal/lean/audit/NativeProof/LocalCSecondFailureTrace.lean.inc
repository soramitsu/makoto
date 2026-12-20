import LocalCSecondFailureReturn
import LocalCSnapshotReply
import LocalCSnapshotSilent

/-!
The second refusal has two legal argument orders for record_reply.
Keep the loads in their actual order, including the insert flag after
printing null. The return checks contribute no public bytes. The six
stdio calls supply the error reply prefix and the complete status field.
-/
namespace NativeProof.LocalCSecond.Refusal
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Policy Files Eval Inserts matchesFiles Event)
open LocalCPrepare (Static Answer Same)
open LocalCAppend (Returned)
open LocalCTableInit (Zero)
open LocalCTest (word)
open LocalCHash (readEvent joinEval joinInserts)
open LocalCRecord (text number)
open LocalCCleanup (errorStatus errorText errorReport errorLine errorOrder errorInserted skipOwner)
open LocalCReply (attempts requests absent)
open LocalCReleaseIds (Trace textEvent)
open LocalCSnapshot (statusEvent statusText gateTrace printTrace lineEvents replyEvents
  bytes bytes_append silent)
open LocalCLookupIO (seq)

def program (v : Visible) (audit rev : Bool) (n : Nat) :=
  seq (failureChecks v audit n) (errorOrder v audit rev ⟨2,n+n,false,false⟩)

def report (m : Memory) (rev : Bool) :=
  if rev then [readEvent m 7040 8,readEvent m 7032 8,statusEvent]
  else [readEvent m 7032 8,readEvent m 7040 8,statusEvent]

def events (m : Memory) (rev : Bool) :=
  report m rev ++ ([textEvent "null"] ++ (readEvent m 216 8 :: lineEvents m))

def prefixText := text "{\"attempts\":1,\"requests\":[48],\"reply\":\"error\",\"previous\":null"

variable {m : Memory} {v : Visible} {n : Nat} {f g : Files} {key : List Byte}

theorem ordinary (v : Visible) (audit : Bool) (n : Nat) (m : Memory) :
    program v audit false n = failure v audit n ∧ events m false = replyEvents m := ⟨rfl,rfl⟩

theorem status (rev : Bool) (request : word v m 7032 8 = some 48)
    (bucket : word v m 7040 8 = some 0) :
    Trace m (errorReport v false rev) (errorReport v true rev) (report m rev) := by
  have printed := Trace.send (m := m) (.formatted (parts := errorStatus 48 0)
    (bs := LocalCPrint.output (errorStatus 48 0)) (by decide) (by decide))
  cases rev <;> simp only [report,errorReport,Bool.false_eq_true,if_true,if_false]
  · apply Trace.read request
    apply Trace.read bucket
    exact printed
  · apply Trace.read bucket
    apply Trace.read request
    exact printed

theorem reply (rev : Bool) (bound : n ≤ 2) (request : word v m 7032 8 = some 48)
    (bucket : word v m 7040 8 = some 0) (flag : word v m 216 8 = some 1)
    (miss : word v m 224 4 = some 0) :
    Trace m (errorOrder v false rev ⟨2,n+n,false,false⟩)
      (errorOrder v true rev ⟨2,n+n,false,false⟩) (events m rev) := by
  unfold events errorOrder
  apply Trace.thenDo (status rev request bucket)
  apply Trace.thenDo (Trace.putText "null" (by simp [text]) (by decide))
  apply Trace.read flag
  apply gateTrace (failureOpen bound false) (by simp) (by decide)
  unfold errorLine lineEvents
  apply Trace.thenDo
  · apply Trace.read request
    exact printTrace (attempts 48) (by decide)
  apply Trace.thenDo
  · unfold requests
    apply Trace.read request
    simp only [if_neg (by decide : 48 ≠ 0)]
    apply Trace.read request
    exact printTrace (number 48) (by decide)
  apply Trace.thenDo (printTrace errorText (by decide))
  apply Trace.read miss
  apply gateTrace (failureOpen bound false) (by simp) (by decide)
  apply Trace.thenDo (printTrace absent (by decide))
  unfold skipOwner
  apply Trace.read flag
  exact Trace.done

theorem exactReturn (p : Policy) (rev : Bool) (io : matchesFiles f g) (stat : Static v m)
    (answer : Answer v m key 0 1 1) (table : Zero m 64 96)
    (request : word v m 7032 8 = some 48) (bucket : word v m 7040 8 = some 0)
    (attempt : word v m 6976 8 = some 1) (flag : word v m 216 8 = some 1)
    (row : word v m 6960 8 = some 2) (active : word v m 880 4 = some 1)
    (tick : word v m 888 8 = some (n+n)) (bound : n ≤ 2) :
    Inserts v (program v false rev n) (program v true rev n) ∧
    ∃ z h w es, Returned v m z ∧ matchesFiles h w ∧
      Eval p (program v false rev n) m f () z h (es ++ events z rev) ∧
      Eval p (program v true rev n) m g () z w (es ++ events z rev) ∧
      bytes 2 (es ++ events z rev) = prefixText ∧ bytes 3 (es ++ events z rev) = statusText := by
  obtain ⟨z,back,both⟩ := failureChecked p stat answer table request attempt row active tick bound
  obtain ⟨_,es,same,left,right⟩ := both.exec f g io
  have keep {a len : Nat} (h : a+len ≤ 880 ∨ 884 ≤ a) : Same m z a len :=
    fun _ _ => back.same _ (by omega)
  obtain ⟨h,w,raw,ran,out,_⟩ := reply rev bound
    ((keep (by decide)).wordAt request) ((keep (by decide)).wordAt bucket)
    ((keep (by decide)).wordAt flag) ((keep (by decide)).wordAt answer.found) p _ _ same
  have add := errorInserted v rev (failureOpen bound false) (by simp)
  refine ⟨joinInserts both.inserted add,z,h,w,es,back,out,joinEval left raw,joinEval right ran,?_,?_⟩
  all_goals
    rw [bytes_append,silent both.inserted right io same (by decide),List.nil_append]
    cases rev <;> rfl

run_cmd do
  checkNativeProofAxioms ``ordinary
  checkNativeProofAxioms ``status
  checkNativeProofAxioms ``reply
  checkNativeProofAxioms ``exactReturn

end NativeProof.LocalCSecond.Refusal
