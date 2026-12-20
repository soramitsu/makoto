import LocalCReadyBlock
import LocalCArenaJournal
import LocalCDirectAppendHandoff

/-!
Recover readability at the actual end of each read, using determinism
to identify the memory produced by allocation and input. An empty
vector contributes no block. A second read keeps every byte of the
earlier block, even when the second vector is empty.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Memory Visible Byte inside)
open LocalCEvaluation (Policy)
open LocalCPrepare
open LocalCAppend (sameResult)
open LocalCMove (Readable)
open LocalCArena (Entry Allocations extent)
open LocalCTest (word)

variable {v : Visible} {m u t : Memory} {i id dst : Nat} {bs key val : List Byte}

theorem inputBlock (p : Policy) (pool : Pool v m i) (idx : i < 2)
    (outside : word v m 880 4 = some 0) (limit : bs.length ≤ 8)
    (target : Target id dst) (run : Run v p (readInput v i id dst bs) m t) (ne : bs ≠ []) :
    Readable t (block i) 36 ∧ Entry t i 65 i bs.length := by
  obtain ⟨u,first,prepared⟩ := prepare p pool idx limit
  obtain ⟨b,allocated,fields,entry⟩ := prepareBlock p pool idx limit ne
  have eq := sameResult first allocated
  subst b
  obtain ⟨add,z,es,ran,w⟩ := LocalCInput.check p (inputStart prepared idx limit target)
  have complete : Run v p (readInput v i id dst bs) m z := by
    unfold readInput
    apply Run.read outside
    · intro x
      split
      · exact LocalCHash.joinInserts first.added add
      · exact .stop
    rw [if_pos ⟨rfl,limit⟩]
    exact first.thenDo ⟨add,es,ran⟩
  have eq := sameResult run complete
  subst z
  exact ⟨filledBlock idx target fields ne w,filledEvent idx target limit ne w entry⟩

theorem secondBlock (p : Policy) (pool : Pool v m i) (idx : i < 2)
    (insert : word v m 216 8 = some 1) (outside : word v m 880 4 = some 0)
    (limit : bs.length ≤ 8) (run : Run v p (second v i bs) m t) (ne : bs ≠ []) :
    Readable t (block i) 36 ∧ Entry t i 65 i bs.length := by
  obtain ⟨u,init,w⟩ := putRun p pool.s 7008 (LocalCInput.descriptor 0 0)
    (by rw [LocalCInput.width]; decide)
  have low (a n : Nat) (bound : a+n ≤ 7008) : Same m u a n := w.same (.inl bound)
  have next : Pool v u i := by
    refine ⟨⟨pool.s.after (mapped w),(low _ _ (by decide)).wordAt pool.live,
      (low _ _ (by decide)).wordAt pool.serial,(low _ _ (by decide)).wordAt pool.tick⟩,by omega,?_,?_⟩
    · intro j hj
      exact (low _ _ (by unfold block;omega)).wordAt (pool.slots j hj)
    · intro j hlo hhi
      rw [w.frame _ (by simp only [inside,LocalCInput.width]; unfold heap at hlo; omega)]
      exact pool.free _ hlo hhi
  have still := (low _ _ (by decide)).wordAt outside
  have target : Target 7000 7008 := ⟨by decide,by decide⟩
  obtain ⟨z,step,_⟩ := read p next idx still limit target
  have last : Run v p (valRead v i bs) u z := by
    apply Run.read ((low _ _ (by decide)).wordAt insert) (valInserted v i bs)
    exact step
  have eq := sameResult run (init.thenDo last)
  subst z
  exact inputBlock p next idx still limit target step ne

theorem pairBlocks (p : Policy) (env : Row v m 1) (keyLimit : key.length ≤ 8)
    (valLimit : val.length ≤ 8) (run : Run v p (pair v key val) m t) :
    Same m t 4384 16 ∧ ∀ j, j < count key val →
      Readable t (block j) 36 ∧ Entry t j 65 j (extent key val j) := by
  have target : Target 6992 24 := ⟨by decide,by decide⟩
  obtain ⟨u,first,left⟩ := read p env.pool (by decide) env.outside keyLimit target
  have fix (a n : Nat) (h : ∀ j, j < n → Fixed (a+j)) : Same m u a n :=
    fun j hj => fixed left (h j hj)
  have test := (fix 216 8 (by intro j hj;unfold Fixed;omega)).wordAt env.flagRead
  have outside := (fix 880 4 (by intro j hj;unfold Fixed;omega)).wordAt env.outside
  have idx : used 0 key < 2 := by unfold used; split <;> decide
  obtain ⟨z,last,right⟩ := valueRun p left.pool idx test outside valLimit (by simp)
  have eq := sameResult run (first.thenDo last)
  subst z
  constructor
  · intro j hj
    rw [right.frame,left.frame]
    all_goals simp only [Spared,Far,Untouched,event,heap,block,inside] <;> omega
  intro j hj
  by_cases prev : j < used 0 key
  · have kept : Same u t (block j) 36 := by
      intro k hk
      apply right.frame
      simp only [Spared,Far,Untouched,event,heap,block,inside]
      omega
    have saved : Same u t (event j) 32 := by
      intro k hk
      apply right.frame
      simp only [Spared,Far,Untouched,event,heap,block,inside]
      omega
    rw [extent,if_pos prev]
    have ne : key ≠ [] := by intro nil; simp [used,nil] at prev
    rw [used,if_neg ne] at prev
    have zero : j = 0 := by omega
    subst j
    obtain ⟨fields,entry⟩ := inputBlock p env.pool (by decide) env.outside keyLimit target first ne
    exact ⟨kept.live fields,entry.keep saved⟩
  · have ne : val ≠ [] := by
      intro nil
      rw [count,used,if_pos nil] at hj
      exact prev hj
    rw [count,used,if_neg ne] at hj
    have current : j = used 0 key := by omega
    rw [extent,if_neg prev,current]
    exact secondBlock p left.pool idx test outside valLimit last ne

run_cmd do
  checkNativeProofAxioms ``inputBlock
  checkNativeProofAxioms ``secondBlock
  checkNativeProofAxioms ``pairBlocks

end NativeProof.LocalCCleanup
