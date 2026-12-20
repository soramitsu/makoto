import LocalCReuseRead

/-!
The value is initialized even on a removal. That branch performs no
input, so the zero incoming value ID must come from the row header.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory Visible Byte inside)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Run used Same putRun valInit reserveInserts enrollInserts fresh)
open LocalCRegrant (Counts)
open LocalCInput (descriptor)
open LocalCImages (Code)
open LocalCDecision (data)
open LocalCTest (word)

def value (v : Visible) (i b : Nat) (xs : List Byte) : Code :=
  LocalCLookupIO.seq (valInit v) (LocalCHash.load v 216 8 fun x =>
    if x = 0 then .done () else input v i b 7000 7008 xs)

variable {v : Visible} {m : Memory} {i s b flag : Nat} {xs : List Byte}

theorem inserted (v : Visible) (i b : Nat) (xs : List Byte) (x : Nat) :
    Inserts v (if x = 0 then (.done () : Code) else input v i b 7000 7008 xs)
      (if x = 0 then .done () else input v i b 7000 7008 xs) := by
  split
  · exact .done
  unfold input
  apply LocalCHash.loadInserts
  intro flag
  split
  · refine LocalCHash.joinInserts ?_ (LocalCInput.inserts ..)
    unfold before
    split
    · exact .done
    unfold fresh
    split
    · exact .stop
    apply LocalCHash.loadInserts
    intro l
    split
    · apply LocalCHash.joinInserts (reserveInserts ..)
      split
      · exact .stop
      · exact enrollInserts ..
    · exact .stop
  · exact .stop

theorem valueRun (p : Policy) (counts : Counts v m i s) (idx : i < 2) (limit : s < 4)
    (test : word v m 216 8 = some flag) (outside : word v m 880 4 = some 0)
    (zero : word v m 7000 8 = some 0) (place : Place b xs) (room : Room m b xs)
    (size : xs.length ≤ 8) (skip : flag = 0 → xs = []) :
    ∃ u, Run v p (value v i b xs) m u ∧ Returned v m u i s b 7000 7008 xs := by
  obtain ⟨u,init,w⟩ := putRun p counts.stat 7008 (descriptor 0 0)
    (by rw [LocalCInput.width]; decide)
  have low (a n : Nat) (bound : a+n ≤ 7008) : Same m u a n := w.same (.inl bound)
  have next : Counts v u i s :=
    ⟨counts.stat.after (LocalCPrepare.mapped w),(low _ _ (by decide)).wordAt counts.live,
      (low _ _ (by decide)).wordAt counts.serial,(low _ _ (by decide)).wordAt counts.tick⟩
  have preserved (j : Nat) (h : Spared i b 7000 7008 xs j) : u j = m j :=
    w.frame j (by rw [LocalCInput.width];exact h.2.2)
  have got := (low _ _ (by decide)).wordAt test
  by_cases off : flag = 0
  · subst flag
    have empty := skip rfl
    subst xs
    have null := place.null rfl
    subst b
    obtain ⟨live,fields⟩ := w.header (by decide) (by decide)
    have dataNil : data u 7008 = [] := by simp [data,fields,LocalCFrame.window]
    have val : Object v u i s 0 7000 7008 [] :=
      ⟨place,size,live,fields,(fun _ h => by cases h),dataNil,
        (low _ _ (by decide)).wordAt zero,fun h => (h rfl).elim⟩
    exact ⟨u,init.thenDo (Run.read got (inserted v i 0 []) Run.skip),next,val,preserved⟩
  have free : Room u b xs := by
    intro j hj
    have nonempty : xs ≠ [] := by intro nil; simp [nil] at hj
    have range := place.range nonempty
    rw [w.frame _ (by simp only [inside,LocalCInput.width];omega)]
    exact room j hj
  obtain ⟨t,run,out⟩ := inputRun p next idx limit ((low _ _ (by decide)).wordAt outside)
    place free size (id := 7000) (dst := 7008) ⟨by decide,by decide⟩
  refine ⟨t,init.thenDo ?_,out.counts,out.obj,fun j h => (out.frame j h).trans (preserved j h)⟩
  apply Run.read got (inserted v i b xs)
  rwa [if_neg off]

run_cmd do
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``valueRun

end NativeProof.LocalCReuse
