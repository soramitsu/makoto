import LocalCDirectReuseEntry
import LocalCDirectReuseReport
import LocalCReuseUnused

/-!
From the initial harness through the second lookup_end. Both programs
are determined before evaluating either. The only second input address
constraints are on the current two objects. The allocation serial,
registry, owner report, lookup arguments and free cells are conclusions.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval matchesFiles necessary)
open LocalCEnter (Order Checked)
open LocalCPrepare (Initial Valid Command count)
open LocalCAppend (Spare)
open LocalCTableInit (Zero)
open LocalCGuardLog (Difference)
open LocalCLookupIO (seq)
open LocalCHash (joinInserts joinEval)
open LocalCRecord (Code)

def plain (v : Visible) (order : List (Fin 4)) (o next : Order) (rev test : Bool)
    (k l : List Byte) (c : Command) (a b : Nat) :=
  seq (seq (rowStart v order o rev test k l c) (pair v a b c.key c.val))
    (plainReport v next)

def observed (v : Visible) (order : List (Fin 4)) (o next : Order) (rev test : Bool)
    (k l : List Byte) (c : Command) (a b : Nat) (delta : Difference) :=
  seq (seq (measured v order o rev test k l c delta) (pair v a b c.key c.val))
    (observedReport v next c delta)

structure Completed (v : Visible) (p : Policy) (m t : Memory) (f g : Files)
    (order : List (Fin 4)) (o : Order) (rev test : Bool) (k l : List Byte)
    (c : Command) (delta : Difference) (a b : Nat) : Prop where
  ready : Ready v t (count k l) a b c
  answer : LocalCPrepare.Answer v t c.key 0 c.insert c.insert
  vacant : ∀ j, 8192 ≤ j → j < 8208 → (t j = .freed ↔
    (j < a ∨ a+c.key.length ≤ j) ∧ (j < b ∨ b+c.val.length ≤ j))
  earlier : ∃ u, Installed v p m u f g order o rev test k l c delta a b ∧
    Unused u a b c.key c.val ∧ Searched v u t c.insert c.key

def Established (v : Visible) (p : Policy) (m : Memory) (f g : Files)
    (order : List (Fin 4)) (o next : Order) (rev test : Bool)
    (k l : List Byte) (c : Command) (a b : Nat) (delta : Difference) :=
  let left := plain v order o next rev test k l c a b
  let right := observed v order o next rev test k l c a b delta
  let post := fun t => Completed v p m t f g order o rev test k l c delta a b
  LocalCSnapshotText.Source ∧ LocalCCleanupText.Source ∧ LocalCAppendText.Source ∧
    Checked v p m f g left right post ∧
    (∀ t r es, Eval p left m f () t r es → Printed f r k l c) ∧
    (∀ t w es, Eval p right m g () t w es → Printed g w k l c)

variable {v : Visible} {m : Memory} {f g : Files} {order : List (Fin 4)}
  {k l : List Byte} {c : Command} {a b : Nat} {delta : Difference}

theorem secondRow (p : Policy) (o next : Order) (rev test : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (zero : Zero m 4384 16) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (first : Valid ⟨c.rows,1,1,k,l⟩) (more : 2 ≤ c.rows)
    (good : Valid c) (plan : Plan a b c.key c.val) :
    Established v p m f g order o next rev test k l c a b delta := by
  obtain ⟨text,cleanup,append,checked,u,h,w,_,input,raw,ran,io',out,err⟩ :=
    installed p o rev test io fresh different init zero grant perm first more good plan
  obtain ⟨added,t,r,s,_,search,ready,left,right,same,one,two,_⟩ :=
    report p next io' different out err good plan input.ready
  obtain ⟨z,_,_,_,entry,_,_,run⟩ := input.path
  obtain ⟨_,exec⟩ := run.exec
  have bound : count k l ≤ 2 := by cases k <;> cases l <;> simp [count,LocalCPrepare.used]
  have free := unused entry.counts bound entry.carried.outside entry.flag entry.zero entry.free
    plan good.keyLimit good.valLimit good.skip (exec f)
  have post : Completed v p m t f g order o rev test k l c delta a b :=
    ⟨ready,search.answer,fun _ lo hi => (free.after search).freedIff ready.registry lo hi,
      u,input,free,search⟩
  have ins := joinInserts checked.added added
  have aRun := joinEval raw left
  have bRun := joinEval ran right
  refine ⟨text,cleanup,append,⟨checked.inputSource,checked.lookupSource,ins,necessary ins bRun,
    t,r,s,_,post,same,aRun,bRun⟩,?_,?_⟩
  · intro z result es e
    obtain ⟨_,_,rfl,_⟩ := LocalCLookup.unique aRun e
    exact one
  · intro z result es e
    obtain ⟨_,_,rfl,_⟩ := LocalCLookup.unique bRun e
    exact two

run_cmd do
  checkNativeProofAxioms ``secondRow

end NativeProof.LocalCReuse
