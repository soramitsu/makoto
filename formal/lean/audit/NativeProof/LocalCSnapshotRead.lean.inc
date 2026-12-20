import LocalCDispatchBytes
import LocalCEntryZero
import LocalCRecordPrint

/-!
Both snapshot routines copy the bucket descriptor from the table before
inspecting the copy. Decode the three fields of that single retained
24-byte aggregate read. The four iterations are unrolled in array order.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible)
open LocalCPrepare (Static)
open LocalCEvaluation (Eval Inserts)
open LocalCEntry (cell zeroPart zeroImage)
open LocalCCandidate (Fields)
open LocalCTableInit (Zero zeroReadable)
open LocalCRecord (Code Runs decode retainSeq)
open LocalCLookupIO (seq publicLoad)
open LocalCGuardLog (effect)

def visit (v : Visible) (i : Nat) (k : Fields → Code) :=
  LocalCDispatch.take v (cell i) fun raw => k (decode raw)

def four (body : Nat → Code) :=
  seq (body 0) (seq (body 1) (seq (body 2) (body 3)))

variable {v : Visible} {m : Memory} {i : Nat} {k l : Fields → Code} {a b : Nat → Code}

theorem visitInserts (rest : ∀ x, Inserts v (k x) (l x)) :
    Inserts v (visit v i k) (visit v i l) :=
  LocalCHash.performInserts (fun _ => rest _)

theorem visitRuns (s : Static v m) (table : Zero m 64 96) (idx : i < 4)
    (rest : Runs m (k ⟨0,0,0⟩) (l ⟨0,0,0⟩)) :
    Runs m (visit v i k) (visit v i l) := by
  have empty : Zero m (cell i) 24 :=
    zeroPart table (by unfold cell; omega) (by unfold cell; omega)
  have allowed := publicLoad (s.pub (a := cell i) (n := 24) (by unfold cell; omega))
  obtain ⟨ok,fixed⟩ := LocalCLookupIO.load (zeroReadable empty)
  have copied : decode (effect m (cell i) 24).reads = ⟨0,0,0⟩ :=
    (LocalCRecord.fields m (cell i)).trans (zeroImage table idx)
  intro p f g io
  obtain ⟨r,w,es,left,right,same,last⟩ := rest p f g io
  refine ⟨r,w,.access (.load (cell i) 24) (effect m (cell i) 24) :: es,?_,?_,same,last⟩
  all_goals
    rw [visit,LocalCDispatch.take,LocalCHash.perform,if_pos allowed]
    apply Eval.access ok
    rwa [fixed,copied]

theorem fourInserts (body : ∀ i, i < 4 → Inserts v (a i) (b i)) :
    Inserts v (four a) (four b) :=
  retainSeq (body 0 (by decide)) (retainSeq (body 1 (by decide))
    (retainSeq (body 2 (by decide)) (body 3 (by decide))))

theorem fourRuns (body : ∀ i, i < 4 → Runs m (a i) (b i)) :
    Runs m (four a) (four b) :=
  Runs.seq (body 0 (by decide)) (Runs.seq (body 1 (by decide))
    (Runs.seq (body 2 (by decide)) (body 3 (by decide))))

run_cmd do
  checkNativeProofAxioms ``visitInserts
  checkNativeProofAxioms ``visitRuns
  checkNativeProofAxioms ``fourInserts
  checkNativeProofAxioms ``fourRuns

end NativeProof.LocalCSnapshot
