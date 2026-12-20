import LocalCDirectAppend
import LocalCAppendRollback

/-!
The first allocation can also be denied. Follow the same call
through pointer reassignment to the entrance of the generated drop
path. The request is retained and the success check cannot pass.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval Event matchesFiles necessary)
open LocalCEnter (Order Checked plain observed)
open LocalCPrepare (Initial Command Valid clock start Run)
open LocalCGuardLog (Difference)
open LocalCHash (joinInserts joinEval)
open LocalCLookupIO (seq)

variable {v : Visible} {m z : Memory} {f g : Files}
  {order : List (Fin 4)} {delta : Difference} {key val : List Byte} {rows : Nat}

def rejected (v : Visible) (p : Policy) (m : Memory) (f g : Files)
    (order : List (Fin 4)) (o : Order) (rev : Bool) (c : Command) (delta : Difference) :=
  let q := start v order c
  let tail := seq (setup v) (generated v rev)
  let checked := seq (setup v) (watchedBody v rev (LocalCPrepare.count c.key c.val))
  LocalCAppendText.Source ∧ Checked v p m f g (seq (plain v q o) tail)
    (seq (observed v q o (clock c.key c.val) delta) checked)
    (fun z => Counters v z ∧ ∃ s, Call v s c.key c.val 1 ∧ Denied v s z c.key c.val ∧
      ∀ u f' g' es, ¬ Eval p (refusedAt v (tags true).1) z f' () u g' es)

theorem firstRefusal (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,1,key,val⟩) :
    rejected v p m f g order o rev ⟨rows,1,1,key,val⟩ delta := by
  obtain ⟨src,lookup,add,_,_,r,w,_,⟨answer,args,counters⟩,files,raw,ran⟩ :=
    handoff p o io fresh different init grant perm good
  obtain ⟨s,begin,call⟩ := setupRun p args answer
  obtain ⟨z,endRun,fail⟩ := denied p rev call
  have reached := counters.after (setupFrame p args.counts.s begin)
  have kept : Preserved s z := fun j h => fail.frame j (by omega)
  obtain ⟨extra,h,_,matching,body,audit⟩ := observedBody p rev files call reached.row endRun
  obtain ⟨_,eval⟩ := begin.exec
  have ins := joinInserts add (joinInserts begin.added extra)
  have seen := joinEval ran (joinEval (eval w) audit)
  exact ⟨LocalCAppendText.source,src,lookup,ins,necessary ins seen,z,r,h,_,
    ⟨reached.after kept,s,call,fail,fun _ _ _ _ => fail.rejected⟩,matching,
    joinEval raw (joinEval (eval r) body),seen⟩

run_cmd do
  checkNativeProofAxioms ``firstRefusal

end NativeProof.LocalCAppend
