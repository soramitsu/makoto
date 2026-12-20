import LocalCRegrantEnroll

/-!
System fresh with an arbitrary available byte range for a new input.
The range can overlap one or both retired buffers. The caller supplies
only a free interval, not a zero image or a never-used address. Derive
the zero image after both the registry and event have been written.
-/
namespace NativeProof.LocalCRegrant
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Policy)
open LocalCPrepare (Run Mapped Same block event fresh reserveRun reserveInserts enrollInserts)
open LocalCHash (joinInserts)

def Outside (i ptr n j : Nat) := Unchanged i j ∧ (j < ptr ∨ ptr+n ≤ j)

variable {m : Memory} {v : Visible} {i s ptr n : Nat}

theorem freshZero (p : Policy) (counts : Counts v m i s) (idx : i < 2) (limit : s < 4)
    (nonempty : 0 < n) (size : n ≤ 8) (lo : 8192 ≤ ptr) (hi : ptr+n ≤ 8208)
    (free : ∀ j, j < n → m (ptr+j) = .freed) :
    ∃ u, Run v p (fresh v ptr n) m u ∧ Allocated v m u i s ptr n ∧
      (∀ j, j < n → u (ptr+j) = .byte 0) ∧ Mapped m u ∧
      (∀ j, Outside i ptr n j → u j = m j) := by
  have grant : LocalCCalloc.Grant v m ptr n :=
    ⟨by omega,by omega,by omega,counts.stat.pub hi,free⟩
  let t := LocalCCalloc.granted m ptr n
  obtain ⟨alloc,space,map⟩ := reserveRun p grant
  obtain ⟨_,_,cleared,unchanged⟩ := LocalCCalloc.calloc grant
  have prev (a : Nat) (h : a+8 ≤ 8192) : Same m t a 8 :=
    fun j hj => unchanged _ (by omega)
  have after : Counts v t i s := ⟨counts.stat.after map,(prev 864 (by decide)).wordAt counts.live,
    (prev 872 (by decide)).wordAt counts.serial,(prev 888 (by decide)).wordAt counts.tick⟩
  obtain ⟨u,run,done⟩ := enrollRun p after idx limit hi
  have frame (j : Nat) (ok : Outside i ptr n j) : u j = m j :=
    (done.frame j ok.1).trans (unchanged j ok.2)
  refine ⟨u,?_,⟨done.counts,done.registered,done.header,done.entry,done.map.onRange space,?_⟩,
    ?_,map.trans done.map,frame⟩
  · unfold fresh
    rw [if_neg (by omega : n ≠ 0),if_neg (by omega : ptr ≠ 0)]
    apply Run.read counts.live
    · intro live
      split
      · exact joinInserts (reserveInserts ..) (enrollInserts ..)
      · exact .stop
    rw [if_pos (by omega : i < 80)]
    exact alloc.thenDo run
  · rintro j ⟨⟨counters,tick,blk,ev⟩,away⟩
    exact frame j ⟨⟨counters,tick,by omega,by omega,by omega⟩,away⟩
  · intro j hj
    rw [done.frame _ (by unfold Unchanged block event; omega)]
    exact cleared j hj

theorem freshRun (p : Policy) (counts : Counts v m i s) (idx : i < 2) (limit : s < 4)
    (nonempty : 0 < n) (size : n ≤ 8) (lo : 8192 ≤ ptr) (hi : ptr+n ≤ 8208)
    (free : ∀ j, j < n → m (ptr+j) = .freed) :
    ∃ u, Run v p (fresh v ptr n) m u ∧ Allocated v m u i s ptr n := by
  obtain ⟨u,run,alloc,_⟩ := freshZero p counts idx limit nonempty size lo hi free
  exact ⟨u,run,alloc⟩

run_cmd do
  checkNativeProofAxioms ``freshZero
  checkNativeProofAxioms ``freshRun

end NativeProof.LocalCRegrant
