import LocalCArenaCapture

/-!
The aggregate assignment in fresh initializes all named Block members,
including the unused suffix of original and the claimed flag. Capture
only reads this block. Later input writes replace the used prefix of
original with initialized bytes. No read includes the tail padding.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Memory Visible Byte inside)
open LocalCEvaluation (Policy)
open LocalCPrepare
open LocalCMove (Readable)
open LocalCArena (Entry allocation)
open LocalCTest (word)

variable {v : Visible} {m u : Memory} {i n id dst : Nat} {bs : List Byte}

theorem enrollBlock (p : Policy) (counts : Counts v m i) (idx : i < 2) (limit : n ≤ 8) :
    ∃ u, Run v p (enroll v (heap i) n) m u ∧
      Readable u (block i) 36 ∧ Entry u i 65 i n := by
  obtain ⟨b,live,step⟩ := bumped p counts.live (by omega) true
  have serial := (live.keep (b := 872) (n := 8) (by decide)).wordAt counts.serial
  obtain ⟨c,num,next⟩ := bumped p serial (by omega) false
  have stat := counts.s.after (live.map.trans num.map)
  have lo : 896 ≤ block i := by unfold block; omega
  have hi : block i + 36 ≤ 4096 := by unfold block; omega
  obtain ⟨d,save,w⟩ := putRun p stat (block i) (image (heap i) n (i+1)) (by rw [size]; omega)
  have fields : Readable d (block i) 36 := by simpa only [size] using w.live
  have same : Same m d 888 8 :=
    (live.keep (by decide)).trans ((num.keep (by decide)).trans (w.same (by omega)))
  obtain ⟨out,record,kept,entry⟩ := allocation p (stat.after (mapped w)) idx (same.wordAt counts.tick)
    (registered stat idx limit w)
  refine ⟨out,?_,kept.live fields,entry⟩
  unfold enroll
  apply step
  · exact fun _ => bumpInserts fun _ => LocalCHash.joinInserts
      (LocalCInput.putInserts ..) (captureInserts ..)
  apply next
  · exact fun _ => LocalCHash.joinInserts (LocalCInput.putInserts ..) (captureInserts ..)
  exact save.thenDo record

theorem prepareBlock (p : Policy) (pool : Pool v m i) (idx : i < 2)
    (limit : bs.length ≤ 8) (ne : bs ≠ []) :
    ∃ u, Run v p (beforeFill v i bs) m u ∧
      Readable u (block i) 36 ∧ Entry u i 65 i bs.length := by
  have lo : 8192 ≤ heap i := by unfold heap; omega
  have hi : heap i+8 ≤ 8208 := by unfold heap; omega
  have pos := List.length_pos_iff.mpr ne
  have grant : LocalCCalloc.Grant v m (heap i) bs.length :=
    ⟨by omega,by omega,by omega,pool.s.pub (by omega),fun j hj => pool.free _ (by omega) (by omega)⟩
  obtain ⟨alloc,_,map⟩ := reserveRun p grant
  have prev (a : Nat) (h : a+8 ≤ 8192) :
      Same m (LocalCCalloc.granted m (heap i) bs.length) a 8 :=
    fun j hj => (LocalCCalloc.calloc grant).2.2.2 _ (by omega)
  have counts : Counts v (LocalCCalloc.granted m (heap i) bs.length) i :=
    ⟨pool.s.after map,(prev 864 (by decide)).wordAt pool.live,
      (prev 872 (by decide)).wordAt pool.serial,(prev 888 (by decide)).wordAt pool.tick⟩
  obtain ⟨u,record,fields⟩ := enrollBlock p counts idx limit
  refine ⟨u,?_,fields⟩
  rw [beforeFill,if_neg ne,fresh,if_neg (by omega : bs.length ≠ 0),if_neg (by omega : heap i ≠ 0)]
  apply Run.read pool.live
  · intro j
    split
    · exact LocalCHash.joinInserts (reserveInserts ..) (enrollInserts ..)
    · exact .stop
  rw [if_pos (by omega : i < 80)]
  exact alloc.thenDo record

theorem filledBlock (idx : i < 2) (target : Target id dst)
    (fields : Readable m (block i) 36) (ne : bs ≠ []) (w : Filled v m u i id dst bs) :
    Readable u (block i) 36 := by
  obtain ⟨⟨lo,hi⟩,loc⟩ := target
  intro j hj
  by_cases touched : inside ⟨block i+24,bs.length⟩ (block i+j)
  · simp only [inside] at touched
    rw [show block i+j = block i+24+(j-24) by omega]
    exact w.original (j-24) (by omega)
  rw [w.frame _ touched]
  · exact fields j hj
  all_goals simp only [inside,address,if_neg ne,block,heap] <;> omega

theorem filledEvent (idx : i < 2) (target : Target id dst) (limit : bs.length ≤ 8) (ne : bs ≠ [])
    (w : Filled v m u i id dst bs) (entry : Entry m i 65 i bs.length) :
    Entry u i 65 i bs.length := by
  obtain ⟨⟨lo,hi⟩,loc⟩ := target
  apply entry.keep
  intro j hj
  apply w.frame
  all_goals simp only [inside,address,if_neg ne,block,heap,event] <;> omega

run_cmd do
  checkNativeProofAxioms ``filledEvent
  checkNativeProofAxioms ``enrollBlock
  checkNativeProofAxioms ``prepareBlock
  checkNativeProofAxioms ``filledBlock

end NativeProof.LocalCCleanup
