import LocalCSecondSetup
import LocalCAppendImages

/-!
The three caller images precede the insert test on both paths.
Read the row, current event count and inside flag after setup.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory)
open LocalCPrepare (clockAt count Command)
open LocalCEvaluation (Policy Files matchesFiles)
open LocalCImages (Certified CanOpen imageSafe sampleSafe imageOut)
open LocalCLookupIO (seqSafe)
open LocalCBucketEnd (initializedWord)
open LocalCAppend (inputs)

variable {v : Visible} {s : Memory} {base a b : Nat} {c : Command}
  {f g : Files} {p : Policy}

private theorem emit {xs} (io : matchesFiles f g) : matchesFiles f (LocalCHex.emit p g xs) := by
  intro i hi
  simpa only [LocalCHex.emit,LocalCEvaluation.put,if_neg (show i ≠ 4 by omega)] using io i hi

private theorem keep {ps a n} (io : matchesFiles f g) :
    matchesFiles f (imageOut p s g ps a n) := emit (emit (emit io))

theorem Call.clock (call : Call v s base a b c) :
    clockAt s = ⟨2,count c.key c.val,true,false⟩ := by
  unfold clockAt
  rw [(initializedWord call.row).2,(initializedWord call.registry.ids.counts.tick).2,
    (initializedWord call.active).2]
  rfl

theorem inputImages (p : Policy) (io : matchesFiles f g) (call : Call v s base a b c) :
    ∃ h, matchesFiles f h ∧ Certified v p s g (inputs (clockAt s)) h := by
  rw [call.clock]
  have bound := limit c.key c.val
  have live : CanOpen ⟨2,count c.key c.val,true,false⟩ :=
    ⟨rfl,by simp,by simp,by change count c.key c.val < 2^64; omega⟩
  refine ⟨_,?_,seqSafe (imageSafe v p g live 66 (by decide) (by decide)
    (LocalCTableInit.zeroReadable call.table)) (seqSafe
    (sampleSafe v p _ live (site := 1) (by simp) (by decide) (by decide) (by decide)
      (.inl rfl) call.registry.left.header)
    (sampleSafe v p _ live (site := 2) (by simp) (by decide) (by decide) (by decide)
      (.inl rfl) call.registry.right.header))⟩
  exact keep (keep (keep io))

run_cmd do
  checkNativeProofAxioms ``emit
  checkNativeProofAxioms ``keep
  checkNativeProofAxioms ``Call.clock
  checkNativeProofAxioms ``inputImages

end NativeProof.LocalCSecond
