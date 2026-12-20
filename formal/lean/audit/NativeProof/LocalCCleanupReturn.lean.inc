import LocalCCleanupPaired

/-!
The failed insert returns error 1. Guard 7 short circuits before
the inactive success payload, guard 8 skips the assignment to old,
and guard 9 sees its initial zero tag. The caller clears inside before
taking the end image. The consistency checks then read the actual
request, growth, capacity, refusal index and miss flag.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval Inserts matchesFiles)
open LocalCPrepare (Static Run Same Answer putRun mapped clockAt)
open LocalCAppend (Returned tags expect expectSafe output charges extent refusedAt oldTag sameAnswer)
open LocalCImages (Certified CanOpen Code imageOut imageSafe)
open LocalCTransferLog (Clock)
open LocalCLookupIO (seq seqSafe)
open LocalCInput (put)
open LocalCBucketEnd (initializedWord)
open LocalCTest (word)

variable {v : Visible} {m u : Memory} {key : List Byte} {f g : Files}
  {c : Clock} {tick : Nat}

def failedGuards (c : Clock) : Code :=
  if (tags false).1 = 0 then .stop else
    seq (expect c 7 0) (seq (expect c 8 0) (expect c 9 (if (tags false).2 = 0 then 0 else 1)))

def failedChecks (v : Visible) :=
  seq (extent v) (seq (refusedAt v (tags false).1) (oldTag v (tags false).2))

def returning (v : Visible) (audit : Bool) (tick : Nat) :=
  let clear := put v 880 [0,0,0,0]
  if audit then seq (failedGuards ⟨1,tick,true,false⟩)
    (seq clear (seq (output ⟨1,tick,false,false⟩) (failedChecks v)))
  else seq clear (failedChecks v)

theorem refusalChecks (p : Policy) (answer : Answer v m key 0 1 1)
    (request : word v m 7032 8 = some 48) (attempt : word v m 6976 8 = some 1) :
    Run v p (failedChecks v) m m := by
  have status : Run v p (refusedAt v (tags false).1) m m := by
    have test (n : Nat) :
        let q : Code := if (tags false).1 = (if n = 1 then 1 else 0) then .done () else .stop
        Inserts v q q := by
      dsimp only
      by_cases yes : n = 1
      · rw [if_pos yes]
        exact .done
      rw [if_neg yes]
      exact .stop
    apply Run.read answer.growth
    · intro grow
      split
      · exact .stop
      exact LocalCHash.loadInserts test
    rw [if_neg (by decide : ¬ 1 = 0)]
    apply Run.read attempt test
    exact Run.skip
  have miss : Run v p (oldTag v (tags false).2) m m := by
    apply Run.read answer.found
    · intro hit
      split
      · exact .done
      · exact .stop
    exact Run.skip
  exact (charges p answer request).thenDo (status.thenDo miss)

theorem refusalGuards (v : Visible) (p : Policy) (m : Memory) (g : Files)
    (live : CanOpen c) (row : c.row ≤ 35) :
    ∃ h, Certified v p m g (failedGuards c) h ∧ ∀ f, matchesFiles f g → matchesFiles f h := by
  refine ⟨_,seqSafe (expectSafe v p m g live row (site := 7) (taken := 0) (by decide) (.inl rfl))
    (seqSafe (expectSafe v p m _ live row (site := 8) (taken := 0) (by decide) (.inl rfl))
      (expectSafe v p m _ live row (site := 9) (taken := 0) (by decide) (.inl rfl))),?_⟩
  exact fun _ io => keepText (keepText (keepText io))

theorem clearInside (p : Policy) (s : Static v m) :
    ∃ u, Run v p (put v 880 [0,0,0,0]) m u ∧ Returned v m u := by
  obtain ⟨u,clear,w⟩ := putRun p s 880 [0,0,0,0] (by decide)
  have live : LocalCMove.Readable u 880 4 := w.live
  refine ⟨u,clear,mapped w,?_,?_⟩
  · rw [LocalCAggregate.publicWord (s.pub (by decide)) live]
    unfold LocalCImages.scalar
    have eq := w.bytes
    change (LocalCFrame.window u ⟨880,4⟩).map LocalCFrame.value = [0,0,0,0] at eq
    rw [eq]
    rfl
  · intro j hj
    exact w.frame j (by change ¬ (880 ≤ j ∧ j < 884);omega)

theorem returned (p : Policy) (io : matchesFiles f g) (s : Static v m)
    (answer : Answer v m key 0 1 1) (request : word v m 7032 8 = some 48)
    (attempt : word v m 6976 8 = some 1) (table : LocalCTableInit.Zero m 64 96)
    (row : word v m 6960 8 = some 1) (events : word v m 888 8 = some tick)
    (inside : word v m 880 4 = some 1) (small : tick ≤ 4) :
    Inserts v (returning v false tick) (returning v true tick) ∧
    ∃ u h es, Returned v m u ∧ matchesFiles f h ∧
      Eval p (returning v false tick) m f () u f es ∧
      Eval p (returning v true tick) m g () u h es := by
  obtain ⟨u,clear,result⟩ := clearInside p s
  have stay {a n : Nat} (h : a+n ≤ 880 ∨ 884 ≤ a) : Same m u a n :=
    fun j hj => result.same _ (by omega)
  have before : clockAt m = ⟨1,tick,true,false⟩ := by
    unfold clockAt
    rw [(initializedWord row).2,(initializedWord events).2,(initializedWord inside).2]
    rfl
  have after : clockAt u = ⟨1,tick,false,false⟩ := by
    unfold clockAt
    rw [(initializedWord ((stay (by decide)).wordAt row)).2,
      (initializedWord ((stay (by decide)).wordAt events)).2,(initializedWord result.outside).2]
    rfl
  have live (active : Bool) : CanOpen ⟨1,tick,active,false⟩ :=
    ⟨rfl,by simp,by simp,by change tick < 2^64; omega⟩
  have checks := refusalChecks p (sameAnswer answer (stay (by decide)))
    ((stay (by decide)).wordAt request) ((stay (by decide)).wordAt attempt)
  have paired : Paired v p m u (returning v false tick) (returning v true tick) := by
    change Paired v p m u (seq (put v 880 [0,0,0,0]) (failedChecks v))
      (seq (failedGuards ⟨1,tick,true,false⟩) (seq (put v 880 [0,0,0,0])
        (seq (output ⟨1,tick,false,false⟩) (failedChecks v))))
    rw [← before,← after]
    apply Paired.before
    · exact fun g => refusalGuards v p m g (by rw [before]; exact live true) (by simp [before])
    apply (Paired.retain clear).thenDo
    apply Paired.before _ (Paired.retain checks)
    intro g
    have readable := (stay (a := 64) (n := 96) (by decide)).live (LocalCTableInit.zeroReadable table)
    refine ⟨_,imageSafe v p g (by rw [after]; exact live false) 69 (by decide) (by decide) readable,?_⟩
    intro f same i hi
    simp only [imageOut,LocalCHex.emit,LocalCEvaluation.put,if_neg (show i ≠ 4 by omega),same i hi]
  obtain ⟨h,es,same,left,right⟩ := paired.exec f g io
  exact ⟨paired.inserted,u,h,es,result,same,left,right⟩

run_cmd do
  checkNativeProofAxioms ``refusalChecks
  checkNativeProofAxioms ``refusalGuards
  checkNativeProofAxioms ``clearInside
  checkNativeProofAxioms ``returned

end NativeProof.LocalCCleanup
