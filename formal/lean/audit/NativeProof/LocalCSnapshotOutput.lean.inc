import LocalCSnapshot
import LocalCSnapshotBytes

/-!
Project the events of the completed snapshot onto its literal JSON
suffix and its entire list of memory operations. All seventeen
conversions are loads. No operation follows a descriptor pointer,
increments the descriptor count or resets a claimed bit.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Action)
open LocalCEvaluation (Event)
open LocalCRecord (text)

def operation : Event → Option Action
  | .access a _ => some a
  | .output .. => none

def onStdout : Event → Bool
  | .access .. => false
  | .output d _ _ => d == 2

theorem snapshotReads (m : Memory) :
    (snapshotEvents m).filterMap operation = [
      .load 64 24, .load 264 8, .load 272 8,
      .load 88 24, .load 416 8, .load 424 8,
      .load 112 24, .load 568 8, .load 576 8,
      .load 136 24, .load 720 8, .load 728 8,
      .load 80 8, .load 104 8, .load 128 8, .load 152 8, .load 864 8] := by
  rfl

theorem snapshotCalls (m : Memory) :
    (snapshotEvents m).length = 35 ∧ (snapshotEvents m).countP onStdout = 18 := by
  exact ⟨rfl,rfl⟩

theorem snapshotBytes (m : Memory) :
    bytes 2 (snapshotEvents m) = text ",\"buckets\":[[],[],[],[]],\"capacity\":[0,0,0,0]}\n" := by
  rfl

theorem snapshotQuiet (m : Memory) : bytes 3 (snapshotEvents m) = [] := by
  rfl

run_cmd do
  checkNativeProofAxioms ``snapshotReads
  checkNativeProofAxioms ``snapshotCalls
  checkNativeProofAxioms ``snapshotBytes
  checkNativeProofAxioms ``snapshotQuiet

end NativeProof.LocalCSnapshot
