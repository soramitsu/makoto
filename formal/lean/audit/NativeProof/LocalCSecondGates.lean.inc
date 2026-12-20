import LocalCSecondDrop

/-!
The failure branch observes the re-assigned pointer and samples the
bound pair before either descriptor is destroyed.
-/
namespace NativeProof.LocalCSecond
open LocalCCleanup (Paired taken keepText)
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy)
open LocalCPrepare (count Same)
open LocalCImages (Code CanOpen sample sampleSafe imageOut wordAt wordAtSafe)
open LocalCAppend (expect expectSafe target targetBound)
open LocalCLookupIO (seq)
open LocalCTransferLog (Clock)

variable {v : Visible} {m u : Memory} {key val : List Byte} {p : Policy}
  {base a b : Nat} {q r : Code}

def beforeDrop (key val : List Byte) (next : Code) :=
  let c := time (count key val) 0
  seq (wordAt c 1 (target key))
    (seq (sample c 8 4096 48) (seq (expect c 4 1) next))

theorem beforeDropRun (env : Start v m base a b key val) (empty : LocalCTableInit.Zero m 64 96)
    (next : Paired v p m u q r) : Paired v p m u q (beforeDrop key val r) := by
  have live := env.state.allowed
  have row : (time (count key val) 0).row ≤ 35 := by simp [time]
  obtain ⟨lo,hi⟩ := targetBound key
  have field : LocalCImages.Field m (target key) := by
    refine ⟨by omega,?_,by omega,LocalCTableInit.zeroReadable (LocalCEntry.zeroPart empty lo (by omega))⟩
    unfold target LocalCEntry.cell
    omega
  have pair : Paired v p m u q (seq (sample (time (count key val) 0) 8 4096 48)
      (seq (expect (time (count key val) 0) 4 1) r)) := by
    apply Paired.before _ (taken live row (site := 4) (by decide) next)
    intro g
    refine ⟨_,sampleSafe v p g live row (site := 8) (by decide) (by decide)
      (by decide) (.inr rfl) env.pairLive,?_⟩
    intro f io i hi
    simp only [imageOut,LocalCHex.emit,LocalCEvaluation.put,if_neg (show i ≠ 4 by omega),io i hi]
  apply Paired.before _ pair
  intro g
  exact ⟨_,wordAtSafe v p g live rfl (site := 1) (by decide) field,fun _ io => keepText io⟩


run_cmd do
  checkNativeProofAxioms ``beforeDropRun

end NativeProof.LocalCSecond
