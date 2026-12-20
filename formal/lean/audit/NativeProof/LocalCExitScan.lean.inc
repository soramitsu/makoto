import LocalCExitHash
import LocalCEntryLayout

/-!
Scratch assignments use disjoint regions in this layout. Even the
uninitialized search-key local on an immediate miss stays allocated.
Track both unchanged bytes and all previously writable positions.
-/
namespace NativeProof.LocalCExit
open LocalCFrame (Memory Visible Region inside install)
open LocalCPrepare (Mapped)
open LocalCHash (wordWritable)
open LocalCLookup (Done Free Locals)
open LocalCEntry (x)
open LocalCBucketEnd (first second last saved Data)

variable {v : Visible} {m u t : Memory} {j : Nat}

def Spared (i : Nat) :=
  i < 8 ∨ (24 ≤ i ∧ i < 48) ∨ (56 ≤ i ∧ i < 160) ∨ (216 ≤ i ∧ i < 224) ∨ 240 ≤ i

structure Frame (m t : Memory) : Prop where
  same : ∀ i, Spared i → t i = m i
  mapped : Mapped m t

theorem Frame.trans (a : Frame m u) (b : Frame u t) : Frame m t :=
  ⟨fun i h => (b.same i h).trans (a.same i h),a.mapped.trans b.mapped⟩

theorem initialFrame (done : Done v m u x) (mapped : Mapped m u) : Frame m u := by
  refine ⟨?_,mapped⟩
  intro i h
  have free : Free x i 1 := by
    unfold Spared at h
    simp only [Free,x,LocalCHash.Apart,LocalCHash.Outside,
      LocalCHash.Separate,LocalCAggregate.Separate]
    omega
  exact done.same free 0 (by decide)

theorem scanFrame (stop : LocalCSearch.State v u t x.scan j) : Frame u t := by
  refine ⟨?_,both stop.writable (wordWritable stop.slot) stop.same⟩
  intro i h
  unfold Spared at h
  apply stop.same <;> simp only [inside,x,Locals.scan] <;> omega

theorem resultFrame (m : Memory) (r : Region) (n : Nat)
    (lo : 224 ≤ r.base) (hi : r.base + r.size ≤ 240) : Frame m (saved m r n) := by
  refine ⟨?_,stored m r.base (LocalCHash.octets r.size n)⟩
  intro i h
  unfold Spared at h
  simp only [saved,install,LocalCBucketEnd.action,LocalCFrame.target,LocalCHash.octetSize]
  apply if_neg
  simp only [inside]
  omega

theorem exitFrame (m u : Memory) (d : Data) : Frame u (last u (x.exit m) d) := by
  have a := resultFrame u ⟨224,4⟩ (LocalCBucketEnd.flag d.hit) (by decide) (by decide)
  have b := resultFrame (first u (x.exit m) d) ⟨228,4⟩
    (LocalCBucketEnd.flag d.grows) (by decide) (by decide)
  have c := resultFrame (second u (x.exit m) d) ⟨232,8⟩ d.nextCap (by decide) (by decide)
  exact a.trans (b.trans c)

run_cmd do
  checkNativeProofAxioms ``Frame.trans
  checkNativeProofAxioms ``initialFrame
  checkNativeProofAxioms ``scanFrame
  checkNativeProofAxioms ``resultFrame
  checkNativeProofAxioms ``exitFrame

end NativeProof.LocalCExit
