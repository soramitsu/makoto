import LocalCVacantFrame
import LocalCDirectAppendHandoff

/-!
Identify the exact allocation and copy frames with the states of
the deterministic first-row input evaluation. The initialized value
local and the test of insert precede the second input. Its slot is
chosen by the first input's actual ownership.
-/
namespace NativeProof.LocalCVacant
open LocalCFrame (Memory Visible Byte inside)
open LocalCEvaluation (Policy)
open LocalCPrepare (Run Same Pool Target Row used heap block Fixed fixed putRun mapped
  prepare inputStart beforeInserts readInput second valRead valInserted pair valueRun)
open LocalCAppend (sameResult)
open LocalCTest (word)

variable {m t : Memory} {v : Visible} {i id dst : Nat} {bs key val : List Byte}

theorem readFrame (p : Policy) (pool : Pool v m i) (idx : i < 2)
    (outside : word v m 880 4 = some 0) (limit : bs.length ≤ 8)
    (target : Target id dst) (run : Run v p (readInput v i id dst bs) m t) :
    Frame m t i bs := by
  obtain ⟨u,first,ready⟩ := prepare p pool idx limit
  obtain ⟨b,also,frame⟩ := reserved p pool idx limit
  have eq := sameResult first also
  subst b
  obtain ⟨added,z,es,ran,w⟩ := LocalCInput.check p (inputStart ready idx limit target)
  have complete : Run v p (readInput v i id dst bs) m z := by
    unfold readInput
    apply Run.read outside
    · intro x
      split
      · exact LocalCHash.joinInserts first.added added
      · exact .stop
    rw [if_pos ⟨rfl,limit⟩]
    exact first.thenDo ⟨added,es,ran⟩
  have eq := sameResult run complete
  subst z
  exact frame.trans (filled idx limit target w)

theorem secondFrame (p : Policy) (pool : Pool v m i) (idx : i < 2)
    (insert : word v m 216 8 = some 1) (outside : word v m 880 4 = some 0)
    (limit : bs.length ≤ 8) (run : Run v p (second v i bs) m t) :
    Frame m t i bs := by
  obtain ⟨u,init,w⟩ := putRun p pool.s 7008 (LocalCInput.descriptor 0 0)
    (by rw [LocalCInput.width]; decide)
  have low (a n : Nat) (bound : a+n ≤ 7008) : Same m u a n := w.same (.inl bound)
  have high (j : Nat) (lo : 8192 ≤ j) : u j = m j :=
    w.frame j (by simp only [inside,LocalCInput.width]; omega)
  have next : Pool v u i := by
    refine ⟨⟨pool.s.after (mapped w),(low _ _ (by decide)).wordAt pool.live,
      (low _ _ (by decide)).wordAt pool.serial,(low _ _ (by decide)).wordAt pool.tick⟩,by omega,?_,?_⟩
    · intro j hj
      exact (low _ _ (by unfold block; omega)).wordAt (pool.slots j hj)
    · intro j hlo hhi
      exact (high j (by unfold heap at hlo; omega)).trans (pool.free j hlo hhi)
  have still := (low _ _ (by decide)).wordAt outside
  have target : Target 7000 7008 := ⟨by decide,by decide⟩
  obtain ⟨z,step,_⟩ := LocalCPrepare.read p next idx still limit target
  have last : Run v p (valRead v i bs) u z := by
    apply Run.read ((low _ _ (by decide)).wordAt insert) (valInserted v i bs)
    exact step
  have eq := sameResult run (init.thenDo last)
  subst z
  have kept := readFrame p next idx still limit target step
  exact fun j lo away => (kept j lo away).trans (high j lo)

theorem pairRemainder (p : Policy) (env : Row v m 1) (keyLimit : key.length ≤ 8)
    (valLimit : val.length ≤ 8) (run : Run v p (pair v key val) m t) :
    Remainder t key val := by
  have target : Target 6992 24 := ⟨by decide,by decide⟩
  obtain ⟨u,first,left⟩ := LocalCPrepare.read p env.pool (by decide) env.outside keyLimit target
  have kept (a n : Nat) (h : ∀ j, j < n → Fixed (a+j)) : Same m u a n :=
    fun j hj => fixed left (h j hj)
  have test := (kept 216 8 (by intro j hj; unfold Fixed; omega)).wordAt env.flagRead
  have outside := (kept 880 4 (by intro j hj; unfold Fixed; omega)).wordAt env.outside
  have idx : used 0 key < 2 := by unfold used; split <;> decide
  obtain ⟨z,last,_⟩ := valueRun p left.pool idx test outside valLimit (by simp)
  have eq := sameResult run (first.thenDo last)
  subst z
  have keyFrame := readFrame p env.pool (by decide) env.outside keyLimit target first
  have valFrame := secondFrame p left.pool idx test outside valLimit last
  intro j lo hi awayKey awayVal
  rw [valFrame j lo awayVal,keyFrame j lo awayKey]
  exact env.pool.free j lo hi

run_cmd do
  checkNativeProofAxioms ``readFrame
  checkNativeProofAxioms ``secondFrame
  checkNativeProofAxioms ``pairRemainder

end NativeProof.LocalCVacant
