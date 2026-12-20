import LocalCSnapshotStep
import LocalCSnapshotOutput
import LocalCReleaseIds
import LocalCRecordTail
import LocalCArenaLoop

/-!
The caller invokes four routines in order. The payload printer resets
ndrops after the third release list and before reading buckets again.
The arena printer resets event_count after the last guard, then the
empty descriptor walk reads and resets its own count.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible Effect Byte)
open LocalCEvaluation (Event)
open LocalCRecord (Code text)
open LocalCPrepare (count assign)
open LocalCLookupIO (seq)
open LocalCHash (readEvent)
open LocalCReleaseIds (report contents reportBytes)
open LocalCRecordTail (tailEvents tailStderr tailStdout)

def recordSnapshot (v : Visible) (audit : Bool) : Code :=
  seq (report v audit) (seq (assign v 6984 0) (LocalCRecordTail.tail v audit))

def printEvents (v : Visible) (audit : Bool) : Code :=
  seq (LocalCArena.walk v audit 4 0) (assign v 888 0)

def printFields (v : Visible) : Code := seq (fieldGuard v) (assign v 4384 0)

def finish (v : Visible) (audit : Bool) : Code :=
  seq (snapshot v audit)
    (seq (recordSnapshot v audit) (seq (printEvents v audit) (printFields v)))

def suffix (m u t : Memory) (key val : List Byte) (a b c : Effect) : List Event :=
  (LocalCReleaseIds.events m (count key val) ++ (cleared 6984 a ++ tailEvents u)) ++
  ((LocalCArena.events u key val ++ cleared 888 b) ++ ([readEvent t 4384 8] ++ cleared 4384 c))

def payload (key val : List Byte) :=
  text (contents (count key val)) ++
    text ",\"buckets\":[[],[],[],[]],\"storage\":[0,0,0,0]}\n" ++ LocalCArena.rendered key val

theorem clearBytes (d addr : Nat) (e : Effect) : bytes d (cleared addr e) = [] := rfl

theorem suffixBytes {v : Visible} {key val : List Byte} {u : Memory}
    (j : LocalCArena.Journal v u key val) (m t : Memory) (a b c : Effect) :
    bytes 2 (suffix m u t key val a b c) = [] ∧
    bytes 3 (suffix m u t key val a b c) = payload key val := by
  obtain ⟨written,quiet⟩ := reportBytes m _ j.bound
  obtain ⟨data,noneOut⟩ := LocalCArena.walkBytes j
  have guard (d : Nat) : bytes d [readEvent t 4384 8] = [] := rfl
  simp only [suffix,bytes_append,clearBytes,guard,quiet,written,tailStdout,tailStderr,
    data,noneOut,List.nil_append,List.append_nil,payload,and_self]

run_cmd do
  checkNativeProofAxioms ``clearBytes
  checkNativeProofAxioms ``suffixBytes

end NativeProof.LocalCSnapshot
