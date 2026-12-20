import LocalCSecondRemoveCleanup
import LocalCSecondRemoveReply
import LocalCSnapshotSilent

/-!
Compose the complete missed removal up to snapshot. The instrumented
and ordinary executions have identical retained events and final memory.
Only record_reply and the stdout fragment contribute public bytes.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval Inserts matchesFiles)
open LocalCRecord (text)
open LocalCReuse (Plan)
open LocalCHash (joinEval joinInserts)
open LocalCLookupIO (seq)
open LocalCSnapshot (bytes bytes_append silent)

def program (v : Visible) (key : List Byte) (rev printRev audit : Bool) :=
  seq (call v key audit) (seq (report v printRev audit)
    (seq (cleanup v key rev audit) (stdout v key audit)))

def prefixText :=
  text "{\"attempts\":0,\"requests\":[],\"reply\":\"ok\",\"previous\":null"
def statusText := text ",\"request\":0,\"grant\":0,\"error\":false,\"previous\":null"

variable {v : Visible} {m : Memory} {base a b rows r : Nat} {key : List Byte}
  {f g : Files}

theorem emitted (p : Policy) (rev printRev : Bool) (io : matchesFiles f g)
    (entry : Call v m base a b ⟨rows,0,r,key,[]⟩) (plan : Plan a b key []) :
    Inserts v (program v key rev printRev false) (program v key rev printRev true) ∧
      ∃ z h w es, Result v m z base a key ∧ matchesFiles h w ∧
        Eval p (program v key rev printRev false) m f () z h es ∧
        Eval p (program v key rev printRev true) m g () z w es ∧
        bytes 2 es = prefixText ∧ bytes 3 es = statusText := by
  obtain ⟨u,invoke,back⟩ := returned p entry plan
  obtain ⟨j,ds,keep,raw,seen⟩ := invoke.exec f g io
  obtain ⟨x,y,left,right,same,_⟩ := reportTrace printRev back p f j keep
  obtain ⟨z,drop,done⟩ := cleaned p rev back
  obtain ⟨k,ns,post,before,after⟩ := drop.exec x y same
  obtain ⟨h,w,out,obs,ok,_⟩ := lineTrace done p x k post
  have project (d : Nat) (pub : d < 4) :
      bytes d (ds ++ (statusEvents u printRev ++ (ns ++ lineEvents z))) =
        bytes d (statusEvents u printRev) ++ bytes d (lineEvents z) := by
    rw [bytes_append,silent invoke.inserted seen io keep pub,List.nil_append,
      bytes_append,bytes_append,silent drop.inserted after same post pub,List.nil_append]
  refine ⟨joinInserts invoke.inserted (joinInserts (reportInserted v printRev)
    (joinInserts drop.inserted (lineAdded v key))),z,h,w,_,done,ok,
    joinEval raw (joinEval left (joinEval before out)),
    joinEval seen (joinEval right (joinEval after obs)),?_,?_⟩
  · rw [project 2 (by decide),(statusBytes u printRev).2,List.nil_append]
    exact (lineBytes z).1
  rw [project 3 (by decide),(lineBytes z).2,List.append_nil]
  exact (statusBytes u printRev).1

run_cmd do
  checkNativeProofAxioms ``emitted

end NativeProof.LocalCSecond.Remove
