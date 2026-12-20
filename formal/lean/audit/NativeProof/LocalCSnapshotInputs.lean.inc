import LocalCSnapshotInputIDs
import LocalCSnapshotStream
import LocalCReleaseIdsTrace

/-!
Retain the argument reads in the selected evaluation order, then the
reads and two stderr calls in record_inputs. The four cases below refer
to ownership of the key and value, independent of their contents.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Event)
open LocalCPrepare (count used)
open LocalCAppend (Arguments ident)
open LocalCRecord (Code Input lead number text args owner)
open LocalCCandidate (metadata)
open LocalCTest (Read Permutation)
open LocalCBucketEnd (reads readEval)
open LocalCReleaseIds (Trace)
open LocalCPrint (output)
open LocalStdioForward (Piece)

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

def inputLine : List Byte → List Byte → String
  | [], [] => "{\"key\":0,\"value\":0"
  | [], _ :: _ => "{\"key\":0,\"value\":1"
  | _ :: _, [] => "{\"key\":1,\"value\":0"
  | _ :: _, _ :: _ => "{\"key\":1,\"value\":2"

def submitted (ps : List Piece) :=
  Event.output 3 (.formatted ps) (.value (output ps).length)

def inputEvents (m : Memory) (o : Permutation) (key val : List Byte) :=
  reads m (args o) ++
    ((reads m (LocalCRecord.key (metadata m 24)) ++ [submitted (lead (ident 0 key))]) ++
     (reads m (owner (metadata m 7008)) ++ [submitted (number (ident (used 0 key) val))]))

variable {v : Visible} {m : Memory} {r : Nat} {key val : List Byte} {α : Type}

theorem operands {q : Read α} {x : α} {k l : α → Code} {es : List Event}
    (got : q.val v m = some x) (next : Trace m (k x) (l x) es) :
    Trace m (q.emit v k) (q.emit v l) (reads m q ++ es) := by
  intro p f g io
  obtain ⟨a,b,left,right,same,last⟩ := next p f g io
  exact ⟨a,b,readEval got left,readEval got right,same,last⟩

theorem readBytes (m : Memory) (d : Nat) (q : Read α) : bytes d (reads m q) = [] := by
  induction q with
  | done | fail => rfl
  | load role a n next ih =>
    cases role <;> exact ih _

theorem sentInput (ps : List Piece)
    (valid : LocalStdioForward.render ps = some (output ps)) (fits : (output ps).length < 4096) :
    Trace m (LocalCRecord.print false ps) (LocalCRecord.print true ps) [submitted ps] :=
  Trace.send (.formatted valid fits)

theorem inputsTrace (o : Permutation) (env : Input v m (count key val) 1)
    (obj : Arguments v m key val r) :
    Trace m (LocalCRecord.plain v o) (LocalCRecord.observed v o) (inputEvents m o key val) := by
  obtain ⟨left,right⟩ := inputIDs env obj
  unfold LocalCRecord.plain LocalCRecord.observed inputEvents
  apply operands (LocalCRecord.argValue o env)
  apply Trace.thenDo
  · unfold LocalCRecord.first
    apply operands left
    cases key
    · exact sentInput (lead 0) rfl (by decide)
    · exact sentInput (lead 1) rfl (by decide)
  · change Trace m ((owner (metadata m 7008)).emit v fun id => LocalCRecord.print false (number id))
      ((owner (metadata m 7008)).emit v fun id => LocalCRecord.print true (number id)) _
    apply operands right
    cases key <;> cases val
    · exact sentInput (number 0) rfl (by decide)
    · exact sentInput (number 1) rfl (by decide)
    · exact sentInput (number 0) rfl (by decide)
    · exact sentInput (number 2) rfl (by decide)

theorem inputsBytes (m : Memory) (o : Permutation) (key val : List Byte) :
    bytes 2 (inputEvents m o key val) = [] ∧
    bytes 3 (inputEvents m o key val) = text (inputLine key val) := by
  simp only [inputEvents,bytes_append,readBytes,List.nil_append]
  cases key <;> cases val <;> simp [inputLine,used,ident] <;> decide

run_cmd do
  checkNativeProofAxioms ``operands
  checkNativeProofAxioms ``readBytes
  checkNativeProofAxioms ``sentInput
  checkNativeProofAxioms ``inputsTrace
  checkNativeProofAxioms ``inputsBytes

end NativeProof.LocalCSnapshot
