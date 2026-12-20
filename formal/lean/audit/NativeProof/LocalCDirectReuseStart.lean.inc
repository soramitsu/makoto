import LocalCVacant
import LocalCDirectRow
import LocalCRegrantState

/-!
Recover the free bytes from the actual refusal and preserve them
through the report and loop header. The command guard also supplies
the zero value ID used in the no-input branch of a removal.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files matchesFiles)
open LocalCEnter (Order)
open LocalCPrepare (Initial Valid count zeroWord)
open LocalCAppend (Spare)
open LocalCTableInit (Zero)
open LocalCGuardLog (Difference)
open LocalCSnapshot (plain observed finished)
open LocalCRow (Reached)
open LocalCTest (word)

variable {v : Visible} {m z : Memory} {f g : Files} {order : List (Fin 4)}
  {key val : List Byte} {rows ins r : Nat} {delta : Difference}

theorem available (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (good : Valid ⟨rows,1,1,key,val⟩)
    (more : 2 ≤ rows)
    (hit : Reached v p m z f g (plain v order o rev ⟨rows,1,1,key,val⟩)
      (observed v order o rev ⟨rows,1,1,key,val⟩ delta) ⟨rows,1,1,key,val⟩ ins r) :
    LocalCRegrant.Counts v z 0 (count key val) ∧
    word v z 216 8 = some ins ∧ word v z 6976 8 = some r ∧
    word v z 6960 8 = some 2 ∧ word v z 6968 8 = some rows ∧
    word v z 7000 8 = some 0 ∧ (∀ j, 8192 ≤ j → j < 8208 → z j = .freed) := by
  obtain ⟨prev,row,branch⟩ := hit.earlier
  obtain ⟨flag,refusal,incoming⟩ := branch.next more
  have carried := hit.carried
  refine ⟨⟨branch.s,carried.live,carried.serial,carried.tick⟩,
    flag,refusal,branch.index,branch.total,zeroWord (branch.s.pub (by decide)) ?_,?_⟩
  · intro i hi
    simpa only [← Nat.add_assoc] using incoming (8+i) (by omega)
  obtain ⟨_,_,_,_,_,_,u,l,w,_,⟨done,s,kept,alloc,_⟩,same,raw,_⟩ :=
    LocalCCleanup.firstRefusal p o rev io fresh different init grant perm good
  have free := LocalCVacant.vacant p o rev io fresh different init grant perm good raw
  obtain ⟨t,_,proof⟩ := finished p s done alloc zero kept good.keyLimit good.valLimit
  obtain ⟨_,_,left,_⟩ := proof.step.exec l w same
  obtain ⟨_,_,_,exec,_⟩ := row.streams
  have eq := (LocalCLookup.unique (LocalCHash.joinEval raw left) exec).2.1
  subst t
  intro j lo hi
  rw [branch.frame j (by unfold LocalCRow.Outside;omega),
    proof.state.frame j (by unfold LocalCSnapshot.Outside;omega)]
  exact free j lo hi

run_cmd do
  checkNativeProofAxioms ``available

end NativeProof.LocalCReuse
