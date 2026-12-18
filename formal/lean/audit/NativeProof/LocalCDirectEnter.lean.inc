import LocalCDirectInputText
import LocalCDirectExact
import LocalCPrepareReport

/-!
Splice a retained prefix, the call to record_inputs, and lookup. Both
trees are fixed before execution. In particular, the observed tree has
no parameter for the memory returned by input construction. The state of
the public streams after record_inputs is determined by the evaluations.
-/
namespace NativeProof.LocalCEnter
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Files Policy Eval Event Inserts Ready matchesFiles necessary)
open LocalCPrepare (Run Pair clock clockAt)
open LocalCEntry (x)
open LocalCImages (Code)
open LocalCGuardLog (Difference)
open LocalCLookup (Schedule Locals Result Entry Tail Room config unique)
open LocalCBucketEnd (State finish segment call)
open LocalCTransferLog (Clock)
open LocalCHash (joinEval joinInserts)
open LocalCLookupIO (seq)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

structure Order where
  record : LocalCTest.Permutation
  lookup : Schedule

def plain (v : Visible) (q : Code) (o : Order) :=
  seq q (seq (LocalCRecord.plain v o.record) (LocalCLookup.program v x o.lookup))

def audit (v : Visible) (o : Schedule) (c : Clock) (delta : Difference) :=
  seq (LocalCHash.measured v c x.hash x.storage o.initial)
    (seq (LocalCSearch.search v (config o c delta) x.scan true)
      (segment v o.final ⟨x.loc,x.insert,0⟩ (call c true true x.storage.owners x.loc o.args o.display)))

def observed (v : Visible) (q : Code) (o : Order) (c : Clock) (delta : Difference) :=
  seq q (seq (LocalCRecord.observed v o.record) (audit v o.lookup c delta))

theorem audit_eq (v : Visible) (m : Memory) (o : Schedule) (c : Clock) (delta : Difference) :
    LocalCLookup.observed v m x o c delta = audit v o c delta := by
  unfold LocalCLookup.observed Locals.exit
  rw [LocalCLookup.segment_eq]
  rfl

structure Checked (v : Visible) (p : Policy) (m : Memory) (f g : Files)
    (left right : Code) (post : Memory → Prop) : Prop where
  inputSource : LocalCInputText.Source
  lookupSource : LocalCSearchText.Source
  added : Inserts v left right
  ready : Ready p right m g
  complete : ∃ t r w es, post t ∧ matchesFiles r w ∧
    Eval p left m f () t r es ∧ Eval p right m g () t w es

variable {v : Visible} {p : Policy} {m u s : Memory} {f g : Files}
  {q left right : Code} {post : Memory → Prop} {delta : Difference}
  {flag : Nat} {key val : List Byte}

theorem Checked.every (h : Checked v p m f g left right post) :
    (∀ t r es, Eval p left m f () t r es → post t ∧
      ∃ w, matchesFiles r w ∧ Eval p right m g () t w es) ∧
    (∀ t w es, Eval p right m g () t w es → post t ∧
      ∃ r, matchesFiles r w ∧ Eval p left m f () t r es) := by
  obtain ⟨_,_,_,_,ok,same,raw,ran⟩ := h.complete
  constructor
  · intro t r es e
    obtain ⟨_,rfl,rfl,rfl⟩ := unique raw e
    exact ⟨ok,_,same,ran⟩
  · intro t w es e
    obtain ⟨_,rfl,rfl,rfl⟩ := unique ran e
    exact ⟨ok,_,same,raw⟩

theorem joined (o : Order) (io : matchesFiles f g) (fresh : g 5 = LocalStdioEffects.initial 5)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (run : Run v p q m u) (inputs : Pair v s u flag key val)
    (entry : Entry v u x) (tail : Tail v u x flag) (room : Room u x flag)
    (result : ∀ j t, Result u x j →
      State v t (x.exit u) (finish (x.exit u) (x.result u flag j)) → post t) :
    Checked v p m f g (plain v q o) (observed v q o (clock key val) delta) post := by
  obtain ⟨_,prefixEval⟩ := run.exec
  obtain ⟨write,r,w,_,first,second,files,untouched⟩ :=
    LocalCRecord.checked p o.record io inputs.inputs
  have now : LocalCGuardLog.Lookup (clockAt u) true := inputs.clockRead.symm ▸ inputs.allowed
  obtain ⟨text,added,_,j,t,out,_,found,same,state,raw,ran⟩ :=
    LocalCLookup.checked p o.lookup files now (fun _ => untouched.trans fresh)
      different entry tail room
  rw [LocalCLookup.projection,audit_eq,inputs.clockRead] at added
  rw [LocalCLookup.projection] at raw
  rw [audit_eq,inputs.clockRead] at ran
  have ins := joinInserts run.added (joinInserts write added)
  have a := joinEval (prefixEval f) (joinEval first raw)
  have b := joinEval (prefixEval g) (joinEval second ran)
  exact ⟨LocalCInputText.source,text,ins,necessary ins b,t,r,out,_,result j t found state,same,a,b⟩

run_cmd do
  checkNativeProofAxioms ``audit_eq
  checkNativeProofAxioms ``Checked.every
  checkNativeProofAxioms ``joined

end NativeProof.LocalCEnter
