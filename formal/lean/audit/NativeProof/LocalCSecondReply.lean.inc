import LocalCSnapshotReply

/-!
The successful growth reports the continuing serial. The first two
loads may occur in either order. Preserve their actual order and
all six public stdio calls. Only the new bucket ID depends on the
prior serial. Its decimal spelling appears on stderr.
-/
namespace NativeProof.LocalCSecond.Success
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Event)
open LocalCRecord (text number)
open LocalCReply (ordered status report attempts requests reply absent line)
open LocalCTransferLog (Clock)
open LocalCImages (CanOpen)
open LocalCTest (word)
open LocalCPrint (Allowed limit output)
open LocalCHash (readEvent)
open LocalCReleaseIds (Trace textEvent)
open LocalCSnapshot (bytes gateTrace printTrace printEvent)

def statusEvent (i : Nat) := Event.output 3 (.formatted (status 48 (i+1)))
  (.value (output (status 48 (i+1))).length)

def reportEvents (m : Memory) (rev : Bool) (i : Nat) :=
  if rev then [readEvent m 7040 8,readEvent m 7032 8,statusEvent i]
  else [readEvent m 7032 8,readEvent m 7040 8,statusEvent i]

def lineEvents (m : Memory) :=
  [readEvent m 7032 8,printEvent (attempts 48)] ++
  ([readEvent m 7032 8,readEvent m 7032 8,printEvent (number 48)] ++
  ([printEvent reply] ++ [readEvent m 224 4,printEvent absent]))

def events (m : Memory) (rev : Bool) (i : Nat) :=
  reportEvents m rev i ++ ([textEvent "null"] ++ (readEvent m 216 8 :: lineEvents m))

def prefixText := text "{\"attempts\":1,\"requests\":[48],\"reply\":\"ok\",\"previous\":null"

def statusText (i : Nat) :=
  text ",\"request\":48,\"grant\":" ++ text (toString (i+1)) ++
    text ",\"error\":false,\"previous\":null"

variable {v : Visible} {m : Memory} {c : Clock} {i : Nat}

theorem reported (bound : i ≤ 4) :
    Trace m (LocalCRecord.print false (status 48 (i+1)))
      (LocalCRecord.print true (status 48 (i+1))) [statusEvent i] := by
  have valid : ∀ x ∈ status 48 (i+1), Allowed x := by
    intro x hx
    simp only [status,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (simp only [Allowed]; omega) | simp [Allowed,text]
  have fits : limit (status 48 (i+1)) < 4096 := by
    simp [limit,status,LocalCPrint.width,text]
  obtain ⟨render,_,len⟩ := LocalCPrint.format valid
  exact Trace.send (.formatted render (Nat.lt_of_le_of_lt len fits))

theorem replyTrace (rev : Bool) (live : CanOpen c) (row : c.row ≤ 35)
    (send : word v m 7032 8 = some 48)
    (bucket : word v m 7040 8 = some (i+1)) (bound : i ≤ 4)
    (flag : word v m 216 8 = some 1) (miss : word v m 224 4 = some 0) :
    Trace m (ordered v false rev c) (ordered v true rev c) (events m rev i) := by
  unfold events ordered
  apply Trace.thenDo
  · cases rev <;> simp only [report,reportEvents,Bool.false_eq_true,if_true,if_false]
    · apply Trace.read send
      apply Trace.read bucket
      exact reported bound
    · apply Trace.read bucket
      apply Trace.read send
      exact reported bound
  apply Trace.thenDo (Trace.putText "null" (by simp [text]) (by decide))
  apply Trace.read flag
  apply gateTrace live row (by decide)
  unfold line lineEvents
  apply Trace.thenDo
  · apply Trace.read send
    exact printTrace (attempts 48) (by decide)
  apply Trace.thenDo
  · unfold requests
    apply Trace.read send
    simp only [if_neg (by decide : 48 ≠ 0)]
    apply Trace.read send
    exact printTrace (number 48) (by decide)
  apply Trace.thenDo (printTrace reply (by decide))
  apply Trace.read miss
  apply gateTrace live row (by decide)
  exact printTrace absent (by decide)

theorem prefixBytes (m : Memory) (rev : Bool) (i : Nat) :
    bytes 2 (events m rev i) = prefixText := by
  cases rev <;> rfl

theorem statusBytes (m : Memory) (rev : Bool) (i : Nat) :
    bytes 3 (events m rev i) = statusText i := by
  have textEq : bytes 3 (events m rev i) =
      (text ",\"request\":48,\"grant\":" ++ (text (toString (i+1)) ++
        text ",\"error\":false,\"previous\":")) ++ text "null" := by
    cases rev <;> rfl
  rw [textEq]
  simp only [statusText,List.append_assoc]
  rfl

run_cmd do
  checkNativeProofAxioms ``reported
  checkNativeProofAxioms ``replyTrace
  checkNativeProofAxioms ``prefixBytes
  checkNativeProofAxioms ``statusBytes

end NativeProof.LocalCSecond.Success
