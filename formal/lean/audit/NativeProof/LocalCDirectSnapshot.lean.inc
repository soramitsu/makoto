import LocalCDirectSnapshotText
import LocalCDirectSnapshotLine
import LocalCSnapshotRow

/-!
First System refusal, from construction through the closing brace of
the loop body. Prove the two complete public lines, the arena lines
and the state after all three resets for the same pair of executions.
The row increment and next loop test lie outside this interval.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Event Eval matchesFiles necessary)
open LocalCEnter (Order Checked)
open LocalCPrepare (Initial Valid Command)
open LocalCAppend (Spare)
open LocalCTableInit (Zero)
open LocalCGuardLog (Difference)
open LocalCLookupIO (seq)
open LocalCHash (joinInserts joinEval)

def plain (v : Visible) (order : List (Fin 4)) (o : Order) (rev : Bool) (c : Command) :=
  seq (LocalCCleanup.original v order o rev c) (finish v false)

def observed (v : Visible) (order : List (Fin 4)) (o : Order) (rev : Bool)
    (c : Command) (delta : Difference) :=
  seq (LocalCCleanup.measured v order o rev c delta) (finish v true)

def Established (v : Visible) (p : Policy) (m : Memory) (f g : Files)
    (order : List (Fin 4)) (o : Order) (rev : Bool) (c : Command) (delta : Difference) :=
  let left := plain v order o rev c
  let right := observed v order o rev c delta
  LocalCSnapshotText.Source ∧ LocalCCleanupText.Source ∧ LocalCAppendText.Source ∧
    Checked v p m f g left right (fun z => Row v p m z f g left right c.key c.val)

variable {v : Visible} {m : Memory} {f g : Files} {order : List (Fin 4)}
  {key val : List Byte} {rows : Nat} {delta : Difference}

theorem firstRefusal (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (good : Valid ⟨rows,1,1,key,val⟩) :
    Established v p m f g order o rev ⟨rows,1,1,key,val⟩ delta := by
  obtain ⟨drop,body,src,lookup,add,_,z,h,w,es,⟨done,s,kept,alloc,_⟩,same,raw,ran⟩ :=
    LocalCCleanup.firstRefusal p o rev io fresh different init grant perm good
  obtain ⟨out,err⟩ := firstOutput p o rev io fresh different init grant perm good raw
  obtain ⟨t,ns,step⟩ := finished p s done alloc zero kept good.keyLimit good.valLimit
  obtain ⟨r,k,left,right,files,_⟩ := step.step.exec h w same
  have inserted := joinInserts add step.step.added
  have original := joinEval raw left
  have measured := joinEval ran right
  exact ⟨LocalCSnapshotText.source,drop,body,src,lookup,inserted,necessary inserted measured,
    t,r,k,_,row done step out err inserted io files original measured,files,original,measured⟩

theorem Row.every {z : Memory} {p : Policy} {a b : LocalCRecord.Code}
    (h : Row v p m z f g a b key val) :
    (∀ u r es, Eval p a m f () u r es → u = z ∧ Output f r key val) ∧
    (∀ u w es, Eval p b m g () u w es → u = z ∧ Output g w key val) := by
  obtain ⟨_,_,_,raw,ran,_,left,right,_⟩ := h.streams
  constructor
  · intro u r es x
    obtain ⟨_,rfl,rfl,_⟩ := LocalCLookup.unique raw x
    exact ⟨rfl,left⟩
  · intro u w es x
    obtain ⟨_,rfl,rfl,_⟩ := LocalCLookup.unique ran x
    exact ⟨rfl,right⟩

run_cmd do
  checkNativeProofAxioms ``firstRefusal
  checkNativeProofAxioms ``Row.every

end NativeProof.LocalCSnapshot
