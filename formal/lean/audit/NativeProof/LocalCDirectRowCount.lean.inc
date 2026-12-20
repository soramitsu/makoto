import LocalCDirectRowCountStart
import LocalCDirectCleanup
import LocalCSnapshotReply

/-!
Recover count at the refusal boundary and preserve it through the
destructors, caller checks and error reply. Determinism associates
each intermediate frame with the supplied complete execution. No
assumption about the contents of this local is needed at entry.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Event Eval matchesFiles)
open LocalCPrepare (Initial Valid Same count block)
open LocalCEnter (Order)
open LocalCAppend (Spare Denied handoff setupRun setupFrame denied)
open LocalCGuardLog (Difference)
open LocalCTest (word)
open LocalCHash (joinEval)
open LocalCLookup (unique)
open LocalCMove (Readable)
open LocalCCleanup (prefixCode original ready cleanup destroyed returned outcome Kept)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m s z : Memory} {f g r : Files} {order : List (Fin 4)}
  {key val : List Byte} {rows : Nat} {delta : Difference} {es : List Event}

theorem prefixCount (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,1,key,val⟩)
    (exec : Eval p (prefixCode v order o rev ⟨rows,1,1,key,val⟩) m f () z r es) :
    word v z 6968 8 = some rows := by
  obtain ⟨_,_,_,_,t,h,_,_,⟨answer,args,_⟩,_,before,_⟩ :=
    handoff p o io fresh different init grant perm good
  have total := lookupCount p o io init perm good before
  obtain ⟨b,start,call⟩ := setupRun p args answer
  have fixed := setupFrame p args.counts.s start
  obtain ⟨u,body,fail⟩ := denied p rev call
  obtain ⟨_,last⟩ := (start.thenDo body).exec
  have eq := (unique (joinEval before (last h)) exec).2.1
  subst u
  have kept : Same t z 6968 8 := by
    intro j hj
    rw [fail.frame _ (by omega)]
    exact fixed _ (by omega)
  exact kept.wordAt total

theorem cleanupCount (p : Policy) (io : matchesFiles f g) (fail : Denied v s m key val)
    (row : word v m 6960 8 = some 1) (empty : word v m 6984 8 = some 0)
    (live : ∀ i, i < count key val → Readable m (block i) 36)
    (exec : Eval p (cleanup v key val false) m f () z r es) :
    Same m z 6968 8 := by
  obtain ⟨u,drop,done⟩ := destroyed p fail row empty live
  obtain ⟨h,_,same,raw,_⟩ := drop.exec f g io
  obtain ⟨answer,request,attempt⟩ := done.inputs fail
  have bound := done.state.bound
  obtain ⟨_,t,k,_,back,kept,left,_⟩ := returned p same done.state.s answer request
    attempt (done.table fail) done.state.row done.state.tick done.state.active (by omega)
  obtain ⟨_,_,reply,_⟩ := replyTrace (outcome fail done back).1 p f k kept
  have eq := (unique (joinEval raw (joinEval left reply)) exec).2.1
  subst t
  intro j hj
  rw [back.same _ (by omega)]
  exact done.frame _ (by unfold Kept; omega)

theorem rowCount (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,1,key,val⟩)
    (exec : Eval p (original v order o rev ⟨rows,1,1,key,val⟩) m f () z r es) :
    word v z 6968 8 = some rows := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨counters,_,_,live,_,_,fail,_⟩,same,raw,_⟩ :=
    ready p o rev io fresh different init grant perm good
  have total := prefixCount p o rev io fresh different init grant perm good raw
  obtain ⟨_,last⟩ := LocalCAppend.suffix raw exec
  exact (cleanupCount p same fail counters.row counters.drops live last).wordAt total

run_cmd do
  checkNativeProofAxioms ``prefixCount
  checkNativeProofAxioms ``cleanupCount
  checkNativeProofAxioms ``rowCount

end NativeProof.LocalCSnapshot
