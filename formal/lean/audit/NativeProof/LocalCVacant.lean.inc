import LocalCVacantInput
import LocalCVacantDrop
import LocalCDirectCleanup
import LocalCSnapshotReply

/-!
Availability of both eight-byte slots after a first-row refusal.
At the drop boundary, all cells outside the two payloads are still
free. The releases make the remaining cells free. The result is for
the byte map of any completed execution through the error reply.
-/
namespace NativeProof.LocalCVacant
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Event Eval matchesFiles)
open LocalCPrepare (Initial Valid booted paired count block)
open LocalCEnter (Order plain)
open LocalCAppend (Spare Denied handoff setupRun setupFrame denied suffix)
open LocalCGuardLog (Difference)
open LocalCTest (word)
open LocalCHash (joinEval)
open LocalCLookup (unique)
open LocalCMove (Readable)
open LocalCCleanup (prefixCode original ready cleanup destroyed returned outcome)
open LocalCSnapshot (replyTrace)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m s z : Memory} {f g r : Files} {order : List (Fin 4)}
  {key val : List Byte} {rows : Nat} {delta : Difference} {es : List Event}

theorem afterLookup (p : Policy) (o : Order) (io : matchesFiles f g)
    (init : Initial v m) (perm : order.Perm [0,1,2,3]) (good : Valid ⟨rows,1,1,key,val⟩)
    (raw : Eval p (plain v (LocalCPrepare.start v order ⟨rows,1,1,key,val⟩) o) m f () z r es) :
    Remainder z key val := by
  obtain ⟨t,boot,zero⟩ := booted p init perm good.start good.limit good.flag good.attempt
  obtain ⟨u,read,inputs⟩ := paired p zero.rowState good.keyLimit good.valLimit good.skip
  have available := pairRemainder p zero.rowState good.keyLimit good.valLimit read
  obtain ⟨_,before⟩ := (boot.thenDo read).exec
  obtain ⟨_,_,_,_,record,_⟩ := LocalCRecord.checked p o.record io inputs.inputs
  obtain ⟨_,rest⟩ := suffix (before f) raw
  obtain ⟨_,lookup⟩ := suffix record rest
  obtain ⟨entry,tail,_,info⟩ := inputs.empty zero
  have room : LocalCLookup.Room u LocalCEntry.x 1 := by
    intro _ _ _
    rw [info]
    decide
  obtain ⟨frame,_⟩ := LocalCExit.preserved entry tail room lookup
  intro j lo hi left right
  exact (frame j (by omega)).trans (available j lo hi left right)

theorem beforeDrop (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,1,key,val⟩)
    (exec : Eval p (prefixCode v order o rev ⟨rows,1,1,key,val⟩) m f () z r es) :
    Remainder z key val := by
  obtain ⟨_,_,_,_,t,h,_,_,⟨answer,args,_⟩,_,before,_⟩ :=
    handoff p o io fresh different init grant perm good
  have available := afterLookup p o io init perm good before
  obtain ⟨b,start,call⟩ := setupRun p args answer
  have fixed := setupFrame p args.counts.s start
  obtain ⟨u,body,fail⟩ := denied p rev call
  obtain ⟨_,last⟩ := (start.thenDo body).exec
  have eq := (unique (joinEval before (last h)) exec).2.1
  subst u
  intro j lo hi left right
  rw [fail.frame _ (by omega),fixed _ (by omega)]
  exact available j lo hi left right

theorem afterReply (p : Policy) (io : matchesFiles f g) (fail : Denied v s m key val)
    (row : word v m 6960 8 = some 1) (empty : word v m 6984 8 = some 0)
    (live : ∀ i, i < count key val → Readable m (block i) 36)
    (rest : Remainder m key val) (exec : Eval p (cleanup v key val false) m f () z r es) :
    ∀ j, 8192 ≤ j → j < 8208 → z j = .freed := by
  obtain ⟨u,drop,done⟩ := destroyed p fail row empty live
  obtain ⟨h,_,same,raw,_⟩ := drop.exec f g io
  obtain ⟨a,_,run,available⟩ := afterDrops p io fail row empty live rest
  have eq := (unique run raw).2.1
  subst a
  obtain ⟨answer,request,attempt⟩ := done.inputs fail
  have bound := done.state.bound
  obtain ⟨_,t,k,_,back,kept,left,_⟩ := returned p same done.state.s answer request
    attempt (done.table fail) done.state.row done.state.tick done.state.active (by omega)
  obtain ⟨_,_,reply,_⟩ := replyTrace (outcome fail done back).1 p f k kept
  have eq := (unique (joinEval raw (joinEval left reply)) exec).2.1
  subst t
  intro j lo hi
  exact (back.same j (by omega)).trans (available j lo hi)

theorem vacant (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,1,key,val⟩)
    (exec : Eval p (original v order o rev ⟨rows,1,1,key,val⟩) m f () z r es) :
    ∀ j, 8192 ≤ j → j < 8208 → z j = .freed := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨counters,_,_,live,_,_,fail,_⟩,same,raw,_⟩ :=
    ready p o rev io fresh different init grant perm good
  have available := beforeDrop p o rev io fresh different init grant perm good raw
  obtain ⟨_,last⟩ := suffix raw exec
  exact afterReply p same fail counters.row counters.drops live available last

run_cmd do
  checkNativeProofAxioms ``afterLookup
  checkNativeProofAxioms ``beforeDrop
  checkNativeProofAxioms ``afterReply
  checkNativeProofAxioms ``vacant

end NativeProof.LocalCVacant
