import LocalCCleanupDrop
import LocalCCleanupBind

/-!
On the null return, mk_vec_grow leaves ok at zero. Read the pointer
word after reassignment, sample the saved pair, and take guard 4.
After the two drops the mk_e9 failure selects guard 5 and mk_fn29
returns zero, selecting guard 6 in mk_fn22. The scalar flags and tags
are by value as in the append projection.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy)
open LocalCPrepare (count Same)
open LocalCImages (Code CanOpen sample sampleSafe imageOut wordAt wordAtSafe)
open LocalCAppend (expect expectSafe target targetBound)
open LocalCLookupIO (seq)
open LocalCTransferLog (Clock)

variable {v : Visible} {m u : Memory} {key val : List Byte} {p : Policy}
  {site : Nat} {q r : Code} {c : Clock}

def beforeDrop (key val : List Byte) (next : Code) :=
  let c := time (count key val) 0
  seq (wordAt c 1 (target key))
    (seq (sample c 8 4096 48) (seq (expect c 4 1) next))

def afterDrop (c : Clock) (next : Code) :=
  seq (expect c 5 1) (seq (expect c 6 1) next)

theorem taken (live : CanOpen c) (row : c.row ≤ 35) (num : site < 2^32)
    (next : Paired v p m u q r) :
    Paired v p m u q (seq (expect c site 1) r) := by
  apply Paired.before _ next
  intro g
  exact ⟨_,expectSafe v p m g live row num (.inr rfl),fun _ io => keepText io⟩

theorem beforeDropRun (env : Start v m key val) (empty : LocalCTableInit.Zero m 64 96)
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

theorem afterDropRun (live : CanOpen c) (row : c.row ≤ 35)
    (next : Paired v p m u q r) : Paired v p m u q (afterDrop c r) :=
  taken live row (site := 5) (by decide) (taken live row (site := 6) (by decide) next)

run_cmd do
  checkNativeProofAxioms ``taken
  checkNativeProofAxioms ``beforeDropRun
  checkNativeProofAxioms ``afterDropRun

end NativeProof.LocalCCleanup
