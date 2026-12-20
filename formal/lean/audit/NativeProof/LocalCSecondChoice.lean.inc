import LocalCSecondSuccess
import LocalCSecondFailureSnapshot
import LocalCSecondRemoveSnapshot

/-!
Select the proved path from the valid command. The order switch
selects the pair reads for insert or the query comparison for remove.
The status loads vary independently on all three paths.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Policy Files matchesFiles Eval Inserts)
open LocalCPrepare (Command Valid count)
open LocalCReuse (Plan)
open LocalCSnapshot (bytes)

def branch (v : Visible) (arg report audit : Bool) (a b : Nat) (c : Command) :=
  if c.insert = 0 then Remove.full v c.key arg report audit
  else if c.refused = 1 then Refusal.full v arg report audit a b c.key c.val
  else success v arg report audit (count c.key c.val)

def result (v : Visible) (base a b : Nat) (c : Command) (m z : Memory) :=
  if c.insert = 0 then Remove.Result v m z base a c.key
  else if c.refused = 1 then Failed v z base a b c
  else Post v z base a b c

def line (c : Command) :=
  if c.insert = 0 then Remove.rowText
  else if c.refused = 1 then LocalCSnapshot.rowText
  else Success.prefixText

def status (base : Nat) (c : Command) :=
  if c.insert = 0 then Remove.statusText
  else if c.refused = 1 then LocalCSnapshot.statusText
  else Success.statusText (base+count c.key c.val)

variable {v : Visible} {m : Memory} {f g : Files} {c : Command} {base a b : Nat}

theorem execute (p : Policy) (arg report : Bool) (io : matchesFiles f g)
    (call : Call v m base a b c) (bound : base ≤ 2) (good : Valid c)
    (plan : Plan a b c.key c.val) :
    let left := branch v arg report false a b c
    let right := branch v arg report true a b c
    Inserts v left right ∧ ∃ z h w es, result v base a b c m z ∧ matchesFiles h w ∧
      Eval p left m f () z h es ∧ Eval p right m g () z w es ∧
      bytes 2 es = line c ∧ bytes 3 es = status base c := by
  dsimp only
  by_cases removal : c.insert = 0
  · have nil := good.skip removal
    have entry : Call v m base a b ⟨c.rows,0,c.refused,c.key,[]⟩ := by
      simpa only [removal,nil] using (show Call v m base a b ⟨c.rows,c.insert,c.refused,c.key,c.val⟩ from call)
    rw [nil] at plan
    obtain ⟨add,z,h,w,_,post,same,raw,ran,out,err,_⟩ := Remove.completed p arg report io entry plan
    simp only [branch,line,status,result,if_pos removal]
    exact ⟨add,z,h,w,_,post,same,raw,ran,out,err⟩
  have ins : c.insert = 1 := by have := good.flag;omega
  by_cases fail : c.refused = 1
  · obtain ⟨add,z,h,w,_,post,same,raw,ran,out,err,_⟩ :=
      Refusal.completed p arg report io call ins fail plan
    simp only [branch,line,status,result,if_neg removal,if_pos fail]
    exact ⟨add,z,h,w,_,post,same,raw,ran,out,err⟩
  simp only [branch,line,status,result,if_neg removal,if_neg fail]
  exact Success.emitted p arg report io call bound ins fail plan

run_cmd do
  checkNativeProofAxioms ``execute

end NativeProof.LocalCSecond
