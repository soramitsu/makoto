import LocalCDirectSnapshot
import LocalCDirectRowCount
import LocalCRowStart

/-!
Connect the actual next loop test to the original successful count
conversion. The two streams retain their complete first-row output.
This interval ends before the next key input, or before the EOF test
if the first row was the last one.
-/
namespace NativeProof.LocalCRow
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Event Eval matchesFiles necessary)
open LocalCEnter (Order Checked)
open LocalCPrepare (Initial Valid Command Same)
open LocalCAppend (Spare)
open LocalCTableInit (Zero)
open LocalCGuardLog (Difference)
open LocalCSnapshot (Row plain observed Output finished rowCount)
open LocalCLookupIO (seq)
open LocalCHash (joinInserts joinEval)
open LocalCTest (word)
open LocalCRecord (Code)

variable {v : Visible} {m z : Memory} {f g h : Files} {order : List (Fin 4)}
  {key val : List Byte} {rows ins r : Nat} {delta : Difference} {es : List Event}

theorem storedCount (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (good : Valid ⟨rows,1,1,key,val⟩)
    (exec : Eval p (plain v order o rev ⟨rows,1,1,key,val⟩) m f () z h es) :
    word v z 6968 8 = some rows := by
  obtain ⟨_,_,_,_,_,_,u,l,w,_,⟨done,s,kept,alloc,_⟩,same,raw,_⟩ :=
    LocalCCleanup.firstRefusal p o rev io fresh different init grant perm good
  have total := rowCount p o rev io fresh different init grant perm good raw
  obtain ⟨t,_,proof⟩ := finished p s done alloc zero kept good.keyLimit good.valLimit
  obtain ⟨_,_,left,_⟩ := proof.step.exec l w same
  have eq := (LocalCLookup.unique (joinEval raw left) exec).2.1
  subst t
  have fixed : Same u z 6968 8 := fun _ _ => proof.state.frame _ (by unfold LocalCSnapshot.Outside;omega)
  exact fixed.wordAt total

structure Reached (v : Visible) (p : Policy) (m z : Memory) (f g : Files)
    (a b : Code) (c : Command) (ins r : Nat) : Prop where
  carried : Carried v z c.key c.val
  earlier : ∃ u, Row v p m u f g a b c.key c.val ∧ Branch v u z c.rows ins r

def Resumed (v : Visible) (p : Policy) (m : Memory) (f g : Files)
    (order : List (Fin 4)) (o : Order) (rev test : Bool) (c : Command)
    (delta : Difference) (ins r : Nat) :=
  let left := plain v order o rev c
  let right := observed v order o rev c delta
  let more := advance v test c.rows ins r
  LocalCSnapshotText.Source ∧ LocalCCleanupText.Source ∧ LocalCAppendText.Source ∧
    Checked v p m f g (seq left more) (seq right more)
      (fun t => Reached v p m t f g left right c ins r) ∧
    ∃ t a b es, Reached v p m t f g left right c ins r ∧
      Eval p (seq left more) m f () t a es ∧ Eval p (seq right more) m g () t b es ∧
      matchesFiles a b ∧ Output f a c.key c.val ∧ Output g b c.key c.val

theorem afterRefusal (p : Policy) (o : Order) (rev test : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (good : Valid ⟨rows,1,1,key,val⟩)
    (ok : 2 ≤ rows → ins ≤ 1 ∧ r ≤ 2) :
    Resumed v p m f g order o rev test ⟨rows,1,1,key,val⟩ delta ins r := by
  obtain ⟨text,cleanup,append,src,lookup,add,_,z,h,w,_,row,same,left,right⟩ :=
    LocalCSnapshot.firstRefusal p o rev io fresh different init zero grant perm good
  have count := storedCount p o rev io fresh different init zero grant perm good left
  obtain ⟨_,_,_,proof⟩ := row.completed
  obtain ⟨t,more,branch⟩ := advanced p test proof.state.s proof.state.row count ok
  obtain ⟨_,run⟩ := more.exec
  have post : Reached v p m t f g _ _ ⟨rows,1,1,key,val⟩ ins r :=
    ⟨branch.carry proof.state,z,row,branch⟩
  have inserted := joinInserts add more.added
  have raw := joinEval left (run h)
  have ran := joinEval right (run w)
  have a := (row.every.1 _ _ _ left).2
  have b := (row.every.2 _ _ _ right).2
  exact ⟨text,cleanup,append,⟨src,lookup,inserted,necessary inserted ran,t,h,w,_,post,same,raw,ran⟩,
    t,h,w,_,post,raw,ran,same,a,b⟩

run_cmd do
  checkNativeProofAxioms ``storedCount
  checkNativeProofAxioms ``afterRefusal

end NativeProof.LocalCRow
