import LocalCSecondFailed
import LocalCSecondFailureTrace
import LocalCSecondObserve

/-!
The second failed request reaches the same error reply even when the
input IDs differ from their slot numbers. The destructor consumes the
two descriptors in order and contributes no bytes to either stream.
-/
namespace NativeProof.LocalCSecond.Refusal
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files matchesFiles Eval Inserts)
open LocalCPrepare (Command count Same)
open LocalCCleanup (Kept)
open LocalCAppend (generated sameAnswer)
open LocalCTableInit (Zero)
open LocalCLookupIO (seq)
open LocalCHash (joinEval joinInserts)
open LocalCReuse (Plan)
open LocalCSnapshot (bytes bytes_append silent statusText)

def body (v : Visible) (rev printRev audit : Bool) (a b : Nat) (key val : List Byte) :=
  let n := count key val
  let first := if audit then watched v rev n else generated v rev
  seq first (seq (destroy v a b key val audit) (program v audit printRev n))

variable {v : Visible} {m : Memory} {f g : Files} {base a b : Nat} {c : Command}

theorem refused (p : Policy) (rev printRev : Bool) (io : matchesFiles f g)
    (call : Call v m base a b c) (ins : c.insert = 1) (fail : c.refused = 1)
    (plan : Plan a b c.key c.val) :
    Inserts v (body v rev printRev false a b c.key c.val)
      (body v rev printRev true a b c.key c.val) ∧
    ∃ z h w es, Failed v z base a b c ∧ matchesFiles h w ∧
      Eval p (body v rev printRev false a b c.key c.val) m f () z h es ∧
      Eval p (body v rev printRev true a b c.key c.val) m g () z w es ∧
      bytes 2 es = prefixText ∧ bytes 3 es = statusText := by
  obtain ⟨t,run,deny⟩ := denied p rev call ins fail
  obtain ⟨add,_,_,same,left,right⟩ := observedBody p rev io call ins run
  obtain ⟨u,both,done⟩ := destroyed p call deny plan
  obtain ⟨_,_,io',raw,ran⟩ := both.exec _ _ same
  have stay {x n : Nat} (ok : 6992 ≤ x ∧ x+n ≤ 7048) : Same t u x n :=
    fun _ _ => done.frame _ (by unfold Kept;omega)
  have low : Same m u 64 96 := done.fixed (c := c) deny (by decide)
  have table : Zero u 64 96 := fun j hj => (low j hj).trans (call.table j hj)
  have lookup := sameAnswer call.lookup (done.fixed (c := c) deny (by decide))
  have flag := (done.fixed (c := c) deny (by decide)).wordAt call.flag
  have attempt := (done.fixed (c := c) deny (by decide)).wordAt call.attempt
  rw [fail] at attempt
  rw [ins] at flag lookup
  obtain ⟨reply,z,h,w,_,back,files,one,two,line,status⟩ := exactReturn p printRev io'
    done.state.s lookup table ((stay (by decide)).wordAt deny.request)
    ((stay (by decide)).wordAt deny.bucket) attempt flag done.state.row done.state.active
    done.state.tick done.state.bound
  refine ⟨joinInserts add (joinInserts both.inserted reply),z,h,w,_,failed call ins deny done back,
    files,joinEval left (joinEval raw one),joinEval right (joinEval ran two),?_,?_⟩
  · rw [bytes_append,silent add right io same (by decide),List.nil_append,
      bytes_append,silent both.inserted ran same io' (by decide),List.nil_append,line]
  · rw [bytes_append,silent add right io same (by decide),List.nil_append,
      bytes_append,silent both.inserted ran same io' (by decide),List.nil_append,status]

run_cmd do
  checkNativeProofAxioms ``refused

end NativeProof.LocalCSecond.Refusal
