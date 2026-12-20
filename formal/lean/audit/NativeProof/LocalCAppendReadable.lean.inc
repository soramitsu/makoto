import LocalCAppendReturned

/-!
The post-call table contains one written descriptor and three
untouched descriptors. The first row keeps its original row number
and gains one allocation tick before returning outside the call.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Memory Visible Byte inside)
open LocalCPrepare (count clockAt)
open LocalCMove (Readable)
open LocalCTest (word)
open LocalCBucketEnd (initializedWord)

variable {v : Visible} {s u t w : Memory} {key val : List Byte} {r : Nat}

theorem Sent.readable (h : Sent v s u t w key val r) : Readable w 64 96 := by
  intro j hj
  rw [h.result.same _ (by omega)]
  by_cases selected : inside ⟨target key,24⟩ (64+j)
  · simp only [inside] at selected
    simpa only [Nat.add_sub_of_le selected.1] using
      h.added.child.words.live (64+j-target key) (by omega)
  · rw [h.added.child.frame _ selected (by simp only [inside];omega),
      grantFrame h.call h.added.allocation _ (by omega)]
    exact ⟨0,h.call.args.table j hj⟩

theorem Sent.clock (h : Sent v s u t w key val r) (row : word v s 6960 8 = some 1) :
    clockAt w = ⟨1,count key val+1,false,false⟩ := by
  have current := (persistCounters h.call h.added.allocation h.stable).1.trans row
  unfold clockAt
  rw [(initializedWord current).2,(initializedWord h.details.counts.tick).2,
    (initializedWord h.result.outside).2]
  rfl

run_cmd do
  checkNativeProofAxioms ``Sent.readable
  checkNativeProofAxioms ``Sent.clock

end NativeProof.LocalCAppend
