import LocalCDirectReuse
import LocalCSecondSetup
import LocalCSecondRemoveText

/-!
Join either second command to the first refusal and second lookup.
The entry to the call is reached by both programs. The public streams
include the first row, the second input record and the new reply bytes.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval Inserts matchesFiles necessary)
open LocalCEnter (Checked Order)
open LocalCPrepare (Command count)
open LocalCReuse (Plan plain observed ownerPrefix)
open LocalCGuardLog (Difference)
open LocalCLookupIO (seq)
open LocalCRecord (Code)
open LocalCSnapshot (rowText stderr bytes writtenBoth)
open LocalStdioEffects (logical)
open LocalCHash (joinInserts joinEval)

def StepResult (v : Visible) (p : Policy) (m : Memory) (f g : Files) (q r : Code)
    (post : Memory → Memory → Prop) (line status : List Nat) :=
  Inserts v q r ∧ ∃ z h w es, post m z ∧ matchesFiles h w ∧
    Eval p q m f () z h es ∧ Eval p r m g () z w es ∧
    bytes 2 es = line ∧ bytes 3 es = status

def Written (f h : Files) (k l : List Byte) (c : Command) (line status : List Nat) :=
  logical (h 2) = (logical (f 2) ++ rowText) ++ line ∧
  logical (h 3) = ((logical (f 3) ++ stderr k l) ++ ownerPrefix k l c) ++ status

def Through (v : Visible) (p : Policy) (m : Memory) (f g : Files)
    (order : List (Fin 4)) (o next : Order) (rev test : Bool)
    (k l : List Byte) (c : Command) (a b : Nat) (delta : Difference)
    (q r : Code) (post : Memory → Memory → Prop) (line status : List Nat) :=
  let prefixA := seq (plain v order o next rev test k l c a b) (LocalCAppend.setup v)
  let prefixB := seq (observed v order o next rev test k l c a b delta) (LocalCAppend.setup v)
  let left := seq prefixA q
  let right := seq prefixB r
  let reached := fun z => ∃ u h w es, Call v u (count k l) a b c ∧ post u z ∧
    Eval p prefixA m f () u h es ∧ Eval p prefixB m g () u w es
  LocalCSnapshotText.Source ∧ LocalCCleanupText.Source ∧ LocalCAppendText.Source ∧
    RemoveText.Source ∧ Checked v p m f g left right reached ∧
    (∀ t h es, Eval p left m f () t h es → Written f h k l c line status) ∧
    (∀ t w es, Eval p right m g () t w es → Written g w k l c line status)

variable {v : Visible} {m : Memory} {f g : Files} {order : List (Fin 4)}
  {k l : List Byte} {c : Command} {a b : Nat} {delta : Difference} {o next : Order}
  {rev test : Bool} {q r : Code} {post : Memory → Memory → Prop} {line status : List Nat}

private theorem extended {p : Policy} {h w x y : Files} {u z : Memory}
    {es : List LocalCEvaluation.Event}
    (left : LocalCReuse.Printed f h k l c) (right : LocalCReuse.Printed g w k l c)
    (add : Inserts v q r) (exec : Eval p r u w () z y es)
    (same : matchesFiles h w) (io : matchesFiles x y)
    (out : bytes 2 es = line) (err : bytes 3 es = status) :
    Written f x k l c line status ∧ Written g y k l c line status := by
  have row := writtenBoth add exec same io (d := 2) (by decide)
  have record := writtenBoth add exec same io (d := 3) (by decide)
  exact ⟨⟨row.1.trans (congr (congrArg List.append left.1) out),
    record.1.trans (congr (congrArg List.append left.2) err)⟩,
    ⟨row.2.trans (congr (congrArg List.append right.1) out),
    record.2.trans (congr (congrArg List.append right.2) err)⟩⟩

attribute [local irreducible] plain observed LocalCAppend.setup

theorem joined (p : Policy) (plan : Plan a b c.key c.val)
    (prior : LocalCReuse.Established v p m f g order o next rev test k l c a b delta)
    (step : ∀ {u h w}, matchesFiles h w → Call v u (count k l) a b c →
      StepResult v p u h w q r post line status) :
    Through v p m f g order o next rev test k l c a b delta q r post line status := by
  obtain ⟨snap,cleanup,append,checked,printed,logged⟩ := prior
  obtain ⟨_,h,w,_,done,same,raw,ran⟩ := checked.complete
  obtain ⟨u,setup,call,_⟩ := setupRun p done.ready plan done.answer
  obtain ⟨_,start⟩ := setup.exec
  obtain ⟨add,z,x,y,_,final,io,one,two,out,err⟩ := step same call
  have headA := joinEval raw (start h)
  have headB := joinEval ran (start w)
  have first := joinEval headA one
  have second := joinEval headB two
  have both := joinInserts (joinInserts checked.added setup.added) add
  have prints := extended (printed _ _ _ raw) (logged _ _ _ ran) add two same io out err
  refine ⟨snap,cleanup,append,RemoveText.source,⟨checked.inputSource,checked.lookupSource,both,
    necessary both second,z,x,y,_,⟨u,h,w,_,call,final,headA,headB⟩,io,first,second⟩,?_,?_⟩
  · intro t result es exec
    obtain ⟨_,_,rfl,_⟩ := LocalCLookup.unique first exec
    exact prints.1
  · intro t result es exec
    obtain ⟨_,_,rfl,_⟩ := LocalCLookup.unique second exec
    exact prints.2

run_cmd do
  checkNativeProofAxioms ``extended
  checkNativeProofAxioms ``joined

end NativeProof.LocalCSecond
