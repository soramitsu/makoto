import LocalCDirectReuseStart
import LocalCReuseReady

/-!
Execute the retained program from the first constructor to the second
record_inputs call. The witness keeps the old state as well as the new
one so that an address can be compared across lifetimes.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval matchesFiles necessary)
open LocalCEnter (Order Checked)
open LocalCPrepare (Initial Valid Command count Run)
open LocalCAppend (Spare)
open LocalCTableInit (Zero)
open LocalCGuardLog (Difference)
open LocalCSnapshot (Output)
open LocalCLookupIO (seq)
open LocalCHash (joinInserts joinEval)
open LocalCTest (word)

def rowStart (v : Visible) (order : List (Fin 4)) (o : Order) (rev test : Bool)
    (k l : List Byte) (c : Command) :=
  seq (LocalCSnapshot.plain v order o rev ⟨c.rows,1,1,k,l⟩)
    (LocalCRow.advance v test c.rows c.insert c.refused)

def measured (v : Visible) (order : List (Fin 4)) (o : Order) (rev test : Bool)
    (k l : List Byte) (c : Command) (delta : Difference) :=
  seq (LocalCSnapshot.observed v order o rev ⟨c.rows,1,1,k,l⟩ delta)
    (LocalCRow.advance v test c.rows c.insert c.refused)

structure Entered (v : Visible) (z : Memory) (k l : List Byte) (c : Command) : Prop where
  carried : LocalCRow.Carried v z k l
  counts : LocalCRegrant.Counts v z 0 (count k l)
  flag : word v z 216 8 = some c.insert
  zero : word v z 7000 8 = some 0
  free : ∀ j, 8192 ≤ j → j < 8208 → z j = .freed

structure Installed (v : Visible) (p : Policy) (m u : Memory) (f g : Files)
    (order : List (Fin 4)) (o : Order) (rev test : Bool) (k l : List Byte)
    (c : Command) (delta : Difference) (a b : Nat) : Prop where
  ready : Ready v u (count k l) a b c
  path : ∃ z h w es, Entered v z k l c ∧
    Eval p (rowStart v order o rev test k l c) m f () z h es ∧
    Eval p (measured v order o rev test k l c delta) m g () z w es ∧
    Run v p (pair v a b c.key c.val) z u

variable {v : Visible} {m : Memory} {f g : Files} {order : List (Fin 4)}
  {k l : List Byte} {c : Command} {a b : Nat} {delta : Difference}

theorem installed (p : Policy) (o : Order) (rev test : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (first : Valid ⟨c.rows,1,1,k,l⟩) (more : 2 ≤ c.rows)
    (good : Valid c) (plan : Plan a b c.key c.val) :
    let left := seq (rowStart v order o rev test k l c) (pair v a b c.key c.val)
    let right := seq (measured v order o rev test k l c delta) (pair v a b c.key c.val)
    LocalCSnapshotText.Source ∧ LocalCCleanupText.Source ∧ LocalCAppendText.Source ∧
    Checked v p m f g left right (fun u => Installed v p m u f g order o rev test k l c delta a b) ∧
    ∃ u h w es, Installed v p m u f g order o rev test k l c delta a b ∧
      Eval p left m f () u h es ∧ Eval p right m g () u w es ∧ matchesFiles h w ∧
      Output f h k l ∧ Output g w k l := by
  obtain ⟨text,cleanup,append,checked,z,h,w,es,hit,left,right,same,out,err⟩ :=
    LocalCRow.afterRefusal p o rev test io fresh different init zero grant perm first
      (ins := c.insert) (r := c.refused) (fun _ => ⟨good.flag,good.attempt⟩)
  obtain ⟨counts,flag,refused,row,total,empty,free⟩ :=
    available p o rev io fresh different init zero grant perm first more hit
  have bound : count k l ≤ 2 := by cases k <;> cases l <;> simp [count,LocalCPrepare.used]
  obtain ⟨u,run,both⟩ := paired p counts bound hit.carried.outside flag empty free
    plan good.keyLimit good.valLimit good.skip
  have post : Installed v p m u f g order o rev test k l c delta a b :=
    ⟨both.ready hit.carried flag refused row total,z,h,w,es,
      ⟨hit.carried,counts,flag,empty,free⟩,left,right,run⟩
  obtain ⟨_,exec⟩ := run.exec
  have added := joinInserts checked.added run.added
  have raw := joinEval left (exec h)
  have ran := joinEval right (exec w)
  exact ⟨text,cleanup,append,
    ⟨checked.inputSource,checked.lookupSource,added,necessary added ran,u,h,w,_,post,same,raw,ran⟩,
    u,h,w,_,post,raw,ran,same,out,err⟩

run_cmd do
  checkNativeProofAxioms ``installed

end NativeProof.LocalCReuse
