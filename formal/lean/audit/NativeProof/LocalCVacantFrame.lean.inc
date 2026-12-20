import LocalCPreparePair

/-!
A payload slot can hold eight bytes, but calloc acquires precisely
the requested length. Track the cells outside that allocation through
zeroing, registration, event capture, memcpy and the two result stores.
An empty argument has an empty interval even when the next nonempty
argument will take its slot.
-/
namespace NativeProof.LocalCVacant
open LocalCFrame (Memory Visible Byte inside)
open LocalCEvaluation (Policy)
open LocalCPrepare (Run Same Pool Counts heap block event beforeFill fresh reserveRun
  enrolled reserveInserts enrollInserts Filled Target address used)

def Outside (i n j : Nat) := j < heap i ∨ heap i + n ≤ j

def Frame (m u : Memory) (i : Nat) (bs : List Byte) :=
  ∀ j, 8192 ≤ j → Outside i bs.length j → u j = m j

def Remainder (m : Memory) (key val : List Byte) :=
  ∀ j, 8192 ≤ j → j < 8208 → Outside 0 key.length j →
    Outside (used 0 key) val.length j → m j = .freed

variable {m u t : Memory} {v : Visible} {i id dst : Nat} {bs : List Byte}

theorem Frame.trans (first : Frame m u i bs) (last : Frame u t i bs) :
    Frame m t i bs :=
  fun j lo outside => (last j lo outside).trans (first j lo outside)

theorem reserved (p : Policy) (pool : Pool v m i) (idx : i < 2) (limit : bs.length ≤ 8) :
    ∃ u, Run v p (beforeFill v i bs) m u ∧ Frame m u i bs := by
  by_cases empty : bs = []
  · rw [beforeFill,if_pos empty]
    exact ⟨m,Run.skip,fun _ _ _ => rfl⟩
  have lo : 8192 ≤ heap i := by unfold heap; omega
  have hi : heap i + 8 ≤ 8208 := by unfold heap; omega
  have pos := List.length_pos_iff.mpr empty
  have grant : LocalCCalloc.Grant v m (heap i) bs.length :=
    ⟨by omega,by omega,by omega,pool.s.pub (by omega),fun j hj => pool.free _ (by omega) (by omega)⟩
  obtain ⟨alloc,_,map⟩ := reserveRun p grant
  have keep := (LocalCCalloc.calloc grant).2.2.2
  have prev (a : Nat) (h : a+8 ≤ 8192) :
      Same m (LocalCCalloc.granted m (heap i) bs.length) a 8 :=
    fun _ _ => keep _ (by omega)
  have counts : Counts v (LocalCCalloc.granted m (heap i) bs.length) i :=
    ⟨pool.s.after map,(prev 864 (by decide)).wordAt pool.live,
      (prev 872 (by decide)).wordAt pool.serial,(prev 888 (by decide)).wordAt pool.tick⟩
  obtain ⟨u,record,fields⟩ := enrolled p counts idx limit
  refine ⟨u,?_,?_⟩
  · rw [beforeFill,if_neg empty,fresh,if_neg (by omega : bs.length ≠ 0),
      if_neg (by omega : heap i ≠ 0)]
    apply Run.read pool.live
    · intro j
      split
      · exact LocalCHash.joinInserts (reserveInserts ..) (enrollInserts ..)
      · exact .stop
    rw [if_pos (by omega : i < 80)]
    exact alloc.thenDo record
  · intro j base away
    rw [fields.frame _ (by unfold LocalCPrepare.Untouched block event; omega)]
    exact keep j away

theorem filled (idx : i < 2) (limit : bs.length ≤ 8) (target : Target id dst)
    (w : Filled v m u i id dst bs) : Frame m u i bs := by
  obtain ⟨⟨_,high⟩,loc⟩ := target
  intro j lo away
  apply w.frame
  · simp only [inside,block]
    omega
  · simp only [inside,address]
    split
    · omega
    · unfold Outside at away
      omega
  · simp only [inside]
    omega
  · simp only [inside]
    omega

run_cmd do
  checkNativeProofAxioms ``Frame.trans
  checkNativeProofAxioms ``reserved
  checkNativeProofAxioms ``filled

end NativeProof.LocalCVacant
