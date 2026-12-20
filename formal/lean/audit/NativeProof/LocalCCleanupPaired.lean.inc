import LocalCAppendImages

/-!
Pair ordinary and instrumented destructor fragments. Every private
submission preserves the relation on the four public streams. The two
evaluations start and finish with identical byte maps and have exactly
the same list of retained actions.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Eval Policy Files Inserts matchesFiles)
open LocalCPrepare (Run)
open LocalCImages (Code Certified CanOpen sample sampleSafe imageOut textOut)
open LocalCLookupIO (seq prefixInserts prefixEval)
open LocalCHash (joinInserts joinEval)
open LocalCTransferLog (Clock)
open LocalCTest (word)

structure Paired (v : Visible) (p : Policy) (m u : Memory) (q r : Code) : Prop where
  inserted : Inserts v q r
  exec : ∀ f g, matchesFiles f g →
    ∃ h es, matchesFiles f h ∧ Eval p q m f () u f es ∧ Eval p r m g () u h es

variable {v : Visible} {p : Policy} {m u t : Memory} {f g : Files}
  {q r a b : Code} {c : Clock} {addr size site : Nat}

theorem Paired.retain (run : Run v p q m u) : Paired v p m u q q := by
  obtain ⟨es,exec⟩ := run.exec
  exact ⟨run.added,fun f g io => ⟨g,es,io,exec f,exec g⟩⟩

theorem Paired.thenDo (first : Paired v p m u q r) (next : Paired v p u t a b) :
    Paired v p m t (seq q a) (seq r b) := by
  refine ⟨joinInserts first.inserted next.inserted,?_⟩
  intro f g io
  obtain ⟨h,_,same,left,right⟩ := first.exec f g io
  obtain ⟨k,_,out,raw,seen⟩ := next.exec f h same
  exact ⟨k,_,out,joinEval left raw,joinEval right seen⟩

theorem Paired.before (ok : ∀ g, ∃ h, Certified v p m g a h ∧
    ∀ f, matchesFiles f g → matchesFiles f h) (next : Paired v p m u q r) :
    Paired v p m u q (seq a r) := by
  obtain ⟨_,safe,_⟩ := ok LocalStdioEffects.initial
  refine ⟨prefixInserts safe.inserted next.inserted,?_⟩
  intro f g io
  obtain ⟨h,ready,same⟩ := ok g
  obtain ⟨k,es,out,left,right⟩ := next.exec f h (same f io)
  exact ⟨k,es,out,left,prefixEval ready right⟩

theorem keepText {ps} (io : matchesFiles f g) :
    matchesFiles f (textOut p g ps) := by
  intro i hi
  simp only [textOut,LocalCHex.emit,LocalCEvaluation.put,if_neg (show i ≠ 4 by omega),io i hi]

def sampleAt (c : Clock) (site addr size : Nat) (next : Code) :=
  LocalCImages.observe 6960 8 fun row =>
    if row ≤ 35 then seq (sample c site addr size) next else next

theorem sampled (now : CanOpen c) (row : c.row ≤ 35) (current : word v m 6960 8 = some c.row)
    (number : site < 2^32) (nonzero : addr ≠ 0) (bound : addr+size < 2^64)
    (width : size = 24 ∨ size = 48) (live : LocalCMove.Readable m addr size)
    (next : Paired v p m u q r) : Paired v p m u q (sampleAt c site addr size r) := by
  have body : Paired v p m u q (seq (sample c site addr size) r) := by
    apply Paired.before _ next
    intro g
    refine ⟨_,sampleSafe v p g now row number nonzero bound width live,?_⟩
    intro f io i hi
    simp only [imageOut,LocalCHex.emit,LocalCEvaluation.put,if_neg (show i ≠ 4 by omega),io i hi]
  constructor
  · apply Inserts.probe (by simp [LocalCFrame.permit,LocalCFrame.target,LocalCFrame.covered])
    intro e
    dsimp only
    split
    · exact body.inserted
    · exact next.inserted
  · intro f g io
    obtain ⟨h,es,out,left,right⟩ := body.exec f g io
    refine ⟨h,es,out,left,?_⟩
    unfold sampleAt
    apply LocalCHash.sampleEval current
    dsimp only
    rw [if_pos row]
    exact right

run_cmd do
  checkNativeProofAxioms ``Paired.retain
  checkNativeProofAxioms ``Paired.thenDo
  checkNativeProofAxioms ``Paired.before
  checkNativeProofAxioms ``keepText
  checkNativeProofAxioms ``sampled

end NativeProof.LocalCCleanup
