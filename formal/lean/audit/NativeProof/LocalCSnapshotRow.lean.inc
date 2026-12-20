import LocalCSnapshotFinish
import LocalCSnapshotReply
import LocalCSnapshotInputs

/-!
The common retained actions determine the complete public lines of
both executions, even for streams whose initial contents are nonempty.
No private probe output occurs in these two projections.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Policy Event Files Eval Inserts matchesFiles)
open LocalCRecord (Code text)
open LocalStdioEffects (logical)

def stderr (key val : List Byte) :=
  (text (inputLine key val) ++ statusText) ++ payload key val

def Output (f h : Files) (key val : List Byte) :=
  logical (h 2) = logical (f 2) ++ rowText ∧
  logical (h 3) = logical (f 3) ++ stderr key val

structure Row (v : Visible) (p : Policy) (m z : Memory) (f g : Files)
    (left right : Code) (key val : List Byte) : Prop where
  completed : ∃ u es, LocalCCleanup.Outcome v u key val ∧ Completed v p u z key val es
  streams : ∃ h w es, Eval p left m f () z h es ∧ Eval p right m g () z w es ∧
    matchesFiles h w ∧ Output f h key val ∧ Output g w key val ∧
    bytes 2 es = rowText ∧ bytes 3 es = stderr key val

variable {v : Visible} {p : Policy} {m u z : Memory} {f g h w : Files}
  {key val : List Byte} {a b : Code} {es ns : List Event}

theorem row (done : LocalCCleanup.Outcome v u key val) (step : Completed v p u z key val ns)
    (head : bytes 2 (es ++ snapshotEvents u) = rowText)
    (err : bytes 3 (es ++ snapshotEvents u) = text (inputLine key val) ++ statusText)
    (add : Inserts v a b) (io : matchesFiles f g) (same : matchesFiles h w)
    (raw : Eval p a m f () z h (es ++ (snapshotEvents u ++ ns)))
    (ran : Eval p b m g () z w (es ++ (snapshotEvents u ++ ns))) :
    Row v p m z f g a b key val := by
  have out : bytes 2 (es ++ (snapshotEvents u ++ ns)) = rowText := by
    rw [← List.append_assoc,bytes_append,head,step.quiet,List.append_nil]
  have log : bytes 3 (es ++ (snapshotEvents u ++ ns)) = stderr key val := by
    rw [← List.append_assoc,bytes_append,err,step.written]
    rfl
  have both := writtenBoth add ran io same (d := 2) (by decide)
  have other := writtenBoth add ran io same (d := 3) (by decide)
  rw [out] at both
  rw [log] at other
  exact ⟨⟨u,ns,done,step⟩,h,w,_,raw,ran,same,⟨both.1,other.1⟩,⟨both.2,other.2⟩,out,log⟩

run_cmd checkNativeProofAxioms ``row

end NativeProof.LocalCSnapshot
