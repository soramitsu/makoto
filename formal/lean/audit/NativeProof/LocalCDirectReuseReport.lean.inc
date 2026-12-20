import LocalCDirectReuseLookup
import LocalCReuseReady
import LocalCReuseRecord
import LocalCSnapshotRow

/-!
Project the exact owner prefix from the retained calls at the start of
row two. The lookup leaves that prefix and the earlier report intact,
even when it writes to the existing private lookup stream.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval Inserts matchesFiles)
open LocalCEnter (Order)
open LocalCPrepare (Command Valid count)
open LocalCGuardLog (Difference)
open LocalCSnapshot (bytes bytes_append writtenBoth Output rowText stderr)
open LocalCLookupIO (seq)
open LocalCHash (joinInserts joinEval)
open LocalCRecord (text)
open LocalStdioEffects (logical)

def plainReport (v : Visible) (o : Order) :=
  seq (LocalCRecord.plain v o.record) (LocalCLookup.program v LocalCEntry.x o.lookup)

def observedReport (v : Visible) (o : Order) (c : Command) (delta : Difference) :=
  seq (LocalCRecord.observed v o.record)
    (LocalCEnter.audit v o.lookup (secondClock c.key c.val) delta)

def ownerPrefix (oldKey oldVal : List Byte) (c : Command) :=
  text (recordLine (count oldKey oldVal) c.insert c.key c.val)

def Printed (f r : Files) (oldKey oldVal : List Byte) (c : Command) :=
  logical (r 2) = logical (f 2) ++ rowText ∧
  logical (r 3) = (logical (f 3) ++ stderr oldKey oldVal) ++ ownerPrefix oldKey oldVal c

variable {v : Visible} {m : Memory} {f g h w : Files} {delta : Difference}
  {a b : Nat} {c : Command} {oldKey oldVal : List Byte}

theorem report (p : Policy) (o : Order) (io : matchesFiles h w)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (first : Output f h oldKey oldVal) (second : Output g w oldKey oldVal)
    (good : Valid c) (plan : Plan a b c.key c.val)
    (before : Ready v m (count oldKey oldVal) a b c) :
    Inserts v (plainReport v o) (observedReport v o c delta) ∧
    ∃ t r k es, Searched v m t c.insert c.key ∧ Ready v t (count oldKey oldVal) a b c ∧
      Eval p (plainReport v o) m h () t r es ∧
      Eval p (observedReport v o c delta) m w () t k es ∧ matchesFiles r k ∧
      Printed f r oldKey oldVal c ∧ Printed g k oldKey oldVal c ∧
      bytes 2 es = [] ∧ bytes 3 es = ownerPrefix oldKey oldVal c := by
  have bound : count oldKey oldVal ≤ 2 := by
    cases oldKey <;> cases oldVal <;> simp [count,LocalCPrepare.used]
  have counts := before.registry.ids.counts
  obtain ⟨r,s,raw,ran,same,_⟩ := recordTrace o.record counts.stat counts.live before.drops
    before.flag bound plan before.registry.left before.registry.right p h w io
  obtain ⟨add,t,k,tail,search,files,left,right,silent,quiet⟩ :=
    secondLookup p o.lookup same different counts.stat before.flag good.flag before.row
      counts.tick before.outside before.table before.owners before.registry.left
  have added := joinInserts (LocalCRecord.inserted v o.record) add
  have done := joinEval ran right
  obtain ⟨out,err⟩ := recordBytes m o.record _ c.insert c.key c.val bound
  have so := writtenBoth added done io files (show 2 < 4 by decide)
  have se := writtenBoth added done io files (show 3 < 4 by decide)
  simp only [bytes_append,out,silent,List.append_nil] at so
  simp only [bytes_append,err,quiet,List.append_nil] at se
  refine ⟨added,t,r,k,_,search,before.after plan search,joinEval raw left,done,files,
    ⟨so.1.trans first.1,?_⟩,⟨so.2.trans second.1,?_⟩,?_,?_⟩
  · rw [se.1,first.2];rfl
  · rw [se.2,second.2];rfl
  · rw [bytes_append,out,silent];rfl
  · rw [bytes_append,err,quiet,List.append_nil];rfl

run_cmd do
  checkNativeProofAxioms ``report

end NativeProof.LocalCReuse
