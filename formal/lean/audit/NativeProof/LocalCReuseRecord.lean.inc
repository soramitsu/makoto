import LocalCReuseRecordFind
import LocalCReuseRecordPrint

/-!
record_inputs takes both descriptors by value in every argument
permutation. In a removal only the key invokes owner_of, and the
second call submits null. An inserted empty vector submits the ID
zero. The retained argument and registry reads come from the live
second-row byte map.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (Static count used)
open LocalCRecord (args lead number owner text)
open LocalCReleaseIds (Trace textEvent)
open LocalCCandidate (metadata)
open LocalCTest (Permutation word)
open LocalCBucketEnd (reads)
open LocalCSnapshot (submitted operands bytes bytes_append readBytes)

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

def recordEvents (m : Memory) (o : Permutation) (base ins : Nat) (key val : List Byte) :=
  reads m (args o) ++
    ((reads m (LocalCRecord.key (metadata m 24)) ++ [submitted (lead (idOf base key))]) ++
     (if ins = 0 then [textEvent "null"] else
       reads m (owner (metadata m 7008)) ++ [submitted (number (idOf (used base key) val))]))

def recordLine (base ins : Nat) (key val : List Byte) :=
  keyText (idOf base key) ++ (if ins = 0 then "null" else toString (idOf (used base key) val))

variable {m : Memory} {v : Visible} {a b base ins : Nat} {key val : List Byte}

theorem recordBounds (bound : base ≤ 2) (key val : List Byte) :
    idOf base key ≤ 4 ∧ idOf (used base key) val ≤ 4 := by
  unfold idOf used
  split <;> split <;> omega

theorem recordTrace (o : Permutation) (s : Static v m)
    (live : word v m 864 8 = some (count key val))
    (drops : word v m 6984 8 = some 0) (flag : word v m 216 8 = some ins)
    (bound : base ≤ 2) (plan : Plan a b key val)
    (left : Object v m 0 base a 6992 24 key)
    (right : Object v m (used 0 key) (used base key) b 7000 7008 val) :
    Trace m (LocalCRecord.plain v o) (LocalCRecord.observed v o)
      (recordEvents m o base ins key val) := by
  obtain ⟨first,last⟩ := ownerIDs live drops plan left right
  obtain ⟨small,other⟩ := recordBounds bound key val
  unfold LocalCRecord.plain LocalCRecord.observed recordEvents
  apply operands (argumentsReady o s flag left.header right.header)
  apply Trace.thenDo
  · unfold LocalCRecord.first
    apply operands first
    exact sendLead small
  · simp only [LocalCRecord.lastCall]
    split
    · exact Trace.putText "null" (by simp [text]) (by decide)
    · apply operands last
      exact sendNumber other

theorem recordBytes (m : Memory) (o : Permutation) (base ins : Nat) (key val : List Byte)
    (bound : base ≤ 2) :
    bytes 2 (recordEvents m o base ins key val) = [] ∧
    bytes 3 (recordEvents m o base ins key val) = text (recordLine base ins key val) := by
  have quiet (ps : List LocalStdioForward.Piece) : bytes 2 [submitted ps] = [] := rfl
  obtain ⟨size,other⟩ := recordBounds bound key val
  unfold recordEvents recordLine
  split
  · simp only [bytes_append,readBytes,quiet,List.nil_append,leadBytes size,textAppend]
    exact ⟨rfl,rfl⟩
  · simp only [bytes_append,readBytes,quiet,List.nil_append,leadBytes size,textAppend,numberBytes other]
    constructor <;> trivial

run_cmd do
  checkNativeProofAxioms ``recordBounds
  checkNativeProofAxioms ``recordTrace
  checkNativeProofAxioms ``recordBytes

end NativeProof.LocalCReuse
