import LocalCReadyPair
import LocalCDirectAppendRefused

/-!
At the entrance to the refusal cleanup, all 36 named bytes of each
live input block are readable. Identify the state with the actual
first refusal execution, retaining its public events and checked
observers. No initialized registry contents are supplied at denial.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Event Eval matchesFiles)
open LocalCEnter (Order Checked plain observed)
open LocalCPrepare (Initial Valid Command count block clock booted paired Same)
open LocalCAppend (Call Counters Denied Spare setup generated watchedBody refusedAt tags
  suffix setupRun setupFrame denied handoff firstRefusal)
open LocalCGuardLog (Difference)
open LocalCLookupIO (seq)
open LocalCMove (Readable)
open LocalCArena (Allocations)
open LocalCPrepare (Run boot event)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m t : Memory} {f g h : Files} {es : List Event}
  {order : List (Fin 4)} {delta : Difference} {key val : List Byte} {rows r : Nat}

-- The gap between the constructor scratch and the event array
-- holds the two static counts field_count and descriptors.
theorem bootFrame (p : Policy) (init : Initial v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,r,key,val⟩) (raw : Run v p (boot v order rows 1 r) m t) :
    Same m t 4384 16 := by
  obtain ⟨s,built,before,_⟩ := LocalCPrepare.tableBuilt p init perm
  obtain ⟨add,u,es,exec,_,frame,_⟩ := LocalCTableInit.checked p perm
    (init.s.pub (by decide)) (init.s.space (by decide))
    (init.s.pub (by decide)) (init.s.space (by decide))
  have eq := LocalCAppend.sameResult built (t := u) ⟨add,es,exec⟩
  subst u
  have live := LocalCPrepare.zeroWord (before.s.pub (a := 864) (n := 8) (by decide))
    (fun j hj => before.zero _ (by omega) (by omega))
  obtain ⟨z,start,_,_,_,kept⟩ := LocalCPrepare.begun p before.s live
    good.start good.limit good.flag good.attempt
  have eq := LocalCAppend.sameResult raw (built.thenDo start)
  subst z
  intro j hj
  rw [kept _ (by simp only [LocalCFrame.inside];omega) (by simp only [LocalCFrame.inside];omega)
    (by simp only [LocalCFrame.inside];omega)]
  exact frame _ (by omega) (by omega)

theorem lookupBlocks (p : Policy) (o : Order) (io : matchesFiles f g)
    (init : Initial v m) (perm : order.Perm [0,1,2,3]) (good : Valid ⟨rows,1,r,key,val⟩)
    (raw : Eval p (plain v (LocalCPrepare.start v order ⟨rows,1,r,key,val⟩) o) m f () t h es) :
    Same m t 4384 16 ∧ Allocations t key val ∧
      ∀ i, i < count key val → Readable t (block i) 36 := by
  obtain ⟨s,boot,zero⟩ := booted p init perm good.start good.limit good.flag good.attempt
  obtain ⟨u,read,inputs⟩ := paired p zero.rowState good.keyLimit good.valLimit good.skip
  obtain ⟨fixed,fields⟩ := pairBlocks p zero.rowState good.keyLimit good.valLimit read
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
  refine ⟨((bootFrame p init perm good boot).trans fixed).trans
    (fun _ _ => frame _ (by omega)),?_,?_⟩
  · intro i hi
    exact (fields i hi).2.keep (fun _ _ => frame _ (by unfold event;omega))
  intro i hi
  have kept : Same u t (block i) 36 := fun _ _ => frame _ (by unfold block; omega)
  exact kept.live (fields i hi).1

def readyToDrop (v : Visible) (p : Policy) (m : Memory) (f g : Files)
    (order : List (Fin 4)) (o : Order) (rev : Bool) (c : Command) (delta : Difference) :=
  let q := LocalCPrepare.start v order c
  let tail := seq (setup v) (generated v rev)
  let checked := seq (setup v) (watchedBody v rev (count c.key c.val))
  LocalCAppendText.Source ∧ Checked v p m f g (seq (plain v q o) tail)
    (seq (observed v q o (clock c.key c.val) delta) checked)
    (fun z => Counters v z ∧ Same m z 4384 16 ∧ Allocations z c.key c.val ∧
      (∀ i, i < count c.key c.val → Readable z (block i) 36) ∧
      ∃ s, Call v s c.key c.val 1 ∧ Denied v s z c.key c.val ∧
        ∀ u f' g' es, ¬ Eval p (refusedAt v (tags true).1) z f' () u g' es)

theorem ready (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,1,key,val⟩) :
    readyToDrop v p m f g order o rev ⟨rows,1,1,key,val⟩ delta := by
  obtain ⟨text,src,lookup,add,safe,z,r,w,es,⟨counters,failed⟩,files,raw,ran⟩ :=
    firstRefusal p o rev io fresh different init grant perm good
  obtain ⟨_,_,_,_,t,h,_,_,⟨answer,args,_⟩,_,before,_⟩ :=
    handoff p o io fresh different init grant perm good
  obtain ⟨preserved,alloc,fields⟩ := lookupBlocks p o io init perm good before
  obtain ⟨s,begin,call⟩ := setupRun p args answer
  have fixed := setupFrame p args.counts.s begin
  obtain ⟨u,body,fail⟩ := denied p rev call
  obtain ⟨_,last⟩ := (begin.thenDo body).exec
  have eq := (LocalCLookup.unique (LocalCHash.joinEval before (last h)) raw).2.1
  subst u
  refine ⟨text,src,lookup,add,safe,z,r,w,es,⟨counters,?_,?_,?_,failed⟩,files,raw,ran⟩
  · apply preserved.trans
    intro j hj
    rw [fail.frame _ (by omega)]
    exact fixed _ (by omega)
  · apply alloc.keep
    intro i hi j hj
    have bound : i < 2 := Nat.lt_of_lt_of_le hi args.bound
    rw [fail.frame _ (by unfold event;omega)]
    exact fixed _ (by unfold event;omega)
  intro i hi
  have bound : i < 2 := Nat.lt_of_lt_of_le hi args.bound
  have kept : Same t z (block i) 36 := by
    intro j hj
    rw [fail.frame _ (by unfold block; omega)]
    exact fixed _ (by unfold block; omega)
  exact kept.live (fields i hi)

run_cmd do
  checkNativeProofAxioms ``bootFrame
  checkNativeProofAxioms ``lookupBlocks
  checkNativeProofAxioms ``ready

end NativeProof.LocalCCleanup
