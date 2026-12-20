import LocalCCleanupOutcome
import LocalCCleanupReturn
import LocalCErrorReply

/-!
Resume at the reassignment of the null pointer. Both executions call
the two destructors, return an error, clear inside, run all consistency
checks and print the failure reply. The final insert read is retained.
There is no write to the owners. The next operation is snapshot.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval Inserts matchesFiles)
open LocalCPrepare (count event block Same Static)
open LocalCAppend (Denied)
open LocalCLookupIO (seq)
open LocalCHash (joinEval joinInserts)
open LocalCImages (CanOpen)
open LocalCMove (Readable)
open LocalCTest (word)

def cleanup (v : Visible) (key val : List Byte) (audit : Bool) :=
  let tick := count key val + count key val
  seq (destroy v key val audit)
    (seq (returning v audit tick) (errorReply v audit ⟨1,tick,false,false⟩))

variable {v : Visible} {m s : Memory} {f g : Files} {key val : List Byte}

theorem cleaned (p : Policy) (io : matchesFiles f g) (fail : Denied v s m key val)
    (row : word v m 6960 8 = some 1) (empty : word v m 6984 8 = some 0)
    (live : ∀ i, i < count key val → Readable m (block i) 36) :
    Inserts v (cleanup v key val false) (cleanup v key val true) ∧
    ∃ z r w es, Outcome v z key val ∧ Static v z ∧ Same m z 4384 16 ∧
      (∀ i, i < count key val → Same m z (event i) 32) ∧
      matchesFiles r w ∧ Eval p (cleanup v key val false) m f () z r es ∧
      Eval p (cleanup v key val true) m g () z w es := by
  obtain ⟨u,drop,done⟩ := destroyed p fail row empty live
  obtain ⟨h,_,same,raw,seen⟩ := drop.exec f g io
  obtain ⟨answer,request,attempt⟩ := done.inputs fail
  have bound := done.state.bound
  obtain ⟨add,z,k,_,back,kept,left,right⟩ := returned p same done.state.s answer request
    attempt (done.table fail) done.state.row done.state.tick done.state.active (by omega)
  obtain ⟨result,history⟩ := outcome fail done back
  have now : CanOpen ⟨1,count key val+count key val,false,false⟩ :=
    ⟨rfl,by simp,by simp,by change count key val+count key val < 2^64;omega⟩
  obtain ⟨print,r,w,_,a,b,files⟩ := replied p now (by simp) kept
    result.request result.bucket result.flag result.lookup.found
  have fixed : Same m z 4384 16 := by
    intro j hj
    rw [back.same _ (by omega)]
    exact done.frame _ (by unfold Kept;omega)
  exact ⟨joinInserts drop.inserted (joinInserts add print),z,r,w,_,result,
    done.state.s.after back.mapped,fixed,history,files,
    joinEval raw (joinEval left a),joinEval seen (joinEval right b)⟩

run_cmd do
  checkNativeProofAxioms ``cleaned

end NativeProof.LocalCCleanup
