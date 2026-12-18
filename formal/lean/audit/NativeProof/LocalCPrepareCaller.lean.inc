import LocalCPrepareWrite

/-!
Successful scanf conversions supply the three size_t results at the
caller boundary. The local assignments and all subsequent guard reads
are retained memory events. The payload-capture build checks count ≤ 35.
The first entry to the for loop also needs a positive count.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Visible Memory Byte inside)
open LocalCEvaluation (Policy Inserts)
open LocalCHash (load)
open LocalCLookupIO (seq)
open LocalCTest (word)
open LocalCImages (Code)

def atMost (v : Visible) (a upper : Nat) : Code :=
  load v a 8 fun n => if n ≤ upper then .done () else .stop

def guardRow (v : Visible) (rev : Bool) : Code :=
  if rev then
    load v 6968 8 fun n => load v 6960 8 fun row => if row ≤ n then .done () else .stop
  else
    load v 6960 8 fun row => load v 6968 8 fun n => if row ≤ n then .done () else .stop

def startRow (v : Visible) (count : Nat) (rev : Bool) : Code :=
  seq (assign v 6968 count)
    (seq (atMost v 6968 35)
      (seq (atMost v 864 0) (seq (assign v 6960 1) (guardRow v rev))))

def flags (v : Visible) (insert refused : Nat) : Code :=
  seq (assign v 216 insert)
    (seq (assign v 6976 refused)
      (seq (atMost v 216 1)
        (seq (atMost v 6976 2) (LocalCInput.put v 6992 (List.replicate 16 0)))))

def beginRow (v : Visible) (count insert refused : Nat) :=
  seq (startRow v count false) (flags v insert refused)

variable {v : Visible} {m u : Memory} {p : Policy} {a b count insert refused : Nat}

theorem withinLimit (p : Policy) (got : word v m a 8 = some b)
    {upper : Nat} (bound : b ≤ upper) : Run v p (atMost v a upper) m m := by
  apply Run.read got
  · intro _
    split
    · exact .done
    · exact .stop
  · rw [if_pos bound]
    exact Run.skip

theorem testRow (p : Policy) (rev : Bool) (row : word v m 6960 8 = some 1)
    (total : word v m 6968 8 = some count) (start : 1 ≤ count) :
    Run v p (guardRow v rev) m m := by
  have keep (i j : Nat) : Inserts v
      (if i ≤ j then (.done () : Code) else .stop)
      (if i ≤ j then (.done () : Code) else .stop) := by
    split
    · exact .done
    · exact .stop
  cases rev
  · unfold guardRow
    simp only [Bool.false_eq_true,if_false]
    apply Run.read row (fun i => LocalCHash.loadInserts (fun j => keep i j))
    apply Run.read total (fun j => keep 1 j)
    rw [if_pos start]
    exact Run.skip
  · unfold guardRow
    simp only [if_true]
    apply Run.read total (fun j => LocalCHash.loadInserts (fun i => keep i j))
    apply Run.read row (fun i => keep i count)
    rw [if_pos start]
    exact Run.skip

theorem rowStarted (p : Policy) (s : Static v m) (empty : word v m 864 8 = some 0)
    (start : 1 ≤ count) (limit : count ≤ 35) (rev : Bool) :
    ∃ u, Run v p (startRow v count rev) m u ∧ Static v u ∧
      word v u 6960 8 = some 1 ∧ word v u 6968 8 = some count ∧
      (∀ j, ¬inside ⟨6960,16⟩ j → u j = m j) := by
  obtain ⟨t,storeCount,total⟩ := assigned p s (a := 6968) (x := count) (by decide) (by omega)
  have still := (total.keep (b := 864) (n := 8) (by decide)).wordAt empty
  have countOk := withinLimit p total.got limit
  have noLive := withinLimit p still (Nat.le_refl 0)
  have next := s.after total.map
  obtain ⟨u,storeRow,row⟩ := assigned p next (a := 6960) (x := 1) (by decide) (by decide)
  have kept := (row.keep (b := 6968) (n := 8) (by decide)).wordAt total.got
  have test := testRow p rev row.got kept start
  refine ⟨u,storeCount.thenDo (countOk.thenDo (noLive.thenDo (storeRow.thenDo test))),
    next.after row.map,row.got,kept,?_⟩
  intro j hj
  simp only [inside] at hj
  exact (row.frame _ (by simp only [inside]; omega)).trans
    (total.frame _ (by simp only [inside]; omega))

private theorem clearedBytes {a n : Nat} (h : LocalCInput.Write m u a (List.replicate n 0)) :
    ∀ j, j < n → u (a+j) = .byte 0 := by
  intro j hj
  have hb := congrArg (fun xs => xs[j]?) h.image
  simpa [LocalCFrame.window,hj] using hb

theorem flagsSet (p : Policy) (s : Static v m) (flag : insert ≤ 1) (attempt : refused ≤ 2) :
    ∃ u, Run v p (flags v insert refused) m u ∧ Static v u ∧
      word v u 216 8 = some insert ∧ word v u 6976 8 = some refused ∧
      (∀ j, j < 16 → u (6992+j) = .byte 0) ∧
      (∀ j, ¬inside ⟨216,8⟩ j → ¬inside ⟨6976,8⟩ j → ¬inside ⟨6992,16⟩ j → u j = m j) := by
  obtain ⟨t,storeInsert,i⟩ := assigned p s (a := 216) (x := insert) (by decide) (by omega)
  have next := s.after i.map
  obtain ⟨q,storeRefused,r⟩ := assigned p next (a := 6976) (x := refused) (by decide) (by omega)
  have keep := (r.keep (b := 216) (n := 8) (by decide)).wordAt i.got
  have getI := withinLimit p keep flag
  have getR := withinLimit p r.got attempt
  have static := next.after r.map
  obtain ⟨u,clear,h⟩ := putRun p static 6992 (List.replicate 16 0) (by decide)
  refine ⟨u,storeInsert.thenDo (storeRefused.thenDo (getI.thenDo (getR.thenDo clear))),
    static.after (mapped h), (h.same (b := 216) (n := 8) (by decide)).wordAt v |>.trans keep,
    (h.same (b := 6976) (n := 8) (by decide)).wordAt v |>.trans r.got, ?_, ?_⟩
  · exact clearedBytes h
  · intro j hi hr hd
    rw [h.frame _ (by rw [List.length_replicate]; exact hd), r.frame _ hr, i.frame _ hi]

theorem begun (p : Policy) (s : Static v m) (empty : word v m 864 8 = some 0)
    (start : 1 ≤ count) (limit : count ≤ 35) (flag : insert ≤ 1) (attempt : refused ≤ 2) :
    ∃ u, Run v p (beginRow v count insert refused) m u ∧ Static v u ∧
      word v u 216 8 = some insert ∧ word v u 6960 8 = some 1 ∧
      (∀ j, ¬inside ⟨216,8⟩ j → ¬inside ⟨6960,24⟩ j → ¬inside ⟨6992,16⟩ j → u j = m j) := by
  obtain ⟨t,entered,fixed,row,_,same⟩ := rowStarted p s empty start limit false
  obtain ⟨u,built,static,ins,_,_,frame⟩ := flagsSet p fixed flag attempt
  have stay : Same t u 6960 8 := by
    intro j hj
    apply frame <;> simp only [inside] <;> omega
  refine ⟨u,entered.thenDo built,static,ins,stay.wordAt row,?_⟩
  intro j hi hr hd
  simp only [inside] at hr
  exact (frame _ hi (by simp only [inside]; omega) hd).trans (same _ (by simp only [inside]; omega))

run_cmd do
  checkNativeProofAxioms ``withinLimit
  checkNativeProofAxioms ``testRow
  checkNativeProofAxioms ``rowStarted
  checkNativeProofAxioms ``flagsSet
  checkNativeProofAxioms ``begun

end NativeProof.LocalCPrepare
