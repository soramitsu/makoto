import LocalCRecordFind
import LocalCRecordPrint

/-!
record_inputs links the freshly constructed arguments to two retained
stderr submissions. Both executions must load both vector arguments.
A missing insertion bypasses the second owner lookup, but still sends
"null". Either call can flush public output. Neither touches file 5.
-/
namespace NativeProof.LocalCRecord
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Tree Policy Files Eval Inserts Ready matchesFiles)
open LocalCLookupIO (seq)
open LocalCCandidate (Fields metadata)
open LocalCTest (Permutation)

def first (v : Visible) (audit : Bool) (w : Fields) : Code :=
  (key w).emit v (fun id => print audit (lead id))

def lastCall (v : Visible) (audit : Bool) (n : Nat) (w : Fields) : Code :=
  if n = 0 then noneValue audit
  else (owner w).emit v (fun id => print audit (number id))

def body (v : Visible) (audit : Bool) (a : Params) :=
  seq (first v audit a.key) (lastCall v audit a.insert a.val)

def plain (v : Visible) (o : Permutation) := (args o).emit v (body v false)
def observed (v : Visible) (o : Permutation) := (args o).emit v (body v true)

variable {v : Visible} {m : Memory} {count insert : Nat} {f g : Files}

theorem inserted (v : Visible) (o : Permutation) :
    Inserts v (plain v o) (observed v o) := by
  apply argTwin
  rintro a _ rfl
  apply retainSeq
  · apply keyTwin
    rintro id _ rfl
    exact discardInserts _ _ _
  · unfold lastCall
    split
    · exact discardInserts _ _ _
    · apply ownerTwin
      rintro id _ rfl
      exact discardInserts _ _ _

theorem record (o : Permutation) (env : Input v m count insert) :
    Runs m (plain v o) (observed v o) := by
  obtain ⟨id,got,small⟩ := keyValue env
  unfold plain observed
  apply runRead (argValue o env)
  apply Runs.seq
  · unfold first
    exact runRead got (firstCall small)
  · unfold lastCall
    split
    · exact nullCall m
    · obtain ⟨other,yes,hi⟩ := ownerValue env env.right
      exact runRead yes (secondCall hi)

theorem checked (p : Policy) (o : Permutation) (io : matchesFiles f g)
    (env : Input v m count insert) :
    Inserts v (plain v o) (observed v o) ∧
    ∃ r w es, Eval p (plain v o) m f () m r es ∧ Eval p (observed v o) m g () m w es ∧
      matchesFiles r w ∧ w 5 = g 5 :=
  ⟨inserted v o,record o env p f g io⟩

theorem ready (p : Policy) (o : Permutation) (io : matchesFiles f g)
    (env : Input v m count insert) : Ready p (observed v o) m g := by
  obtain ⟨add,_,_,_,_,run,_⟩ := checked p o io env
  exact LocalCEvaluation.necessary add run

run_cmd do
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``record
  checkNativeProofAxioms ``checked
  checkNativeProofAxioms ``ready

end NativeProof.LocalCRecord
