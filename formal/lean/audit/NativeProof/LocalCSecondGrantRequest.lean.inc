import LocalCGrant
import LocalCRegrantState

/-!
The request consumes no allocation ID. Both branches share the
guard reads and store request = 48. They can start at any live
count and serial. Only the successful continuation calls fresh.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Static Run Updated assign assigned assignInserts)
open LocalCGrant (allocate attempt withFresh finish withFreshInserts finishInserts)
open LocalCRegrant (Counts)
open LocalCImages (Code)
open LocalCHash (load loadInserts joinInserts)
open LocalCLookupIO (seq)
open LocalCTest (word)

variable {v : Visible} {m : Memory} {i s refused : Nat} {k : Nat → Code}

theorem branches (cont : ∀ a, Inserts v (k a) (k a)) (r : Nat) :
    let q := if r = 1 then k 0 else withFresh v (finish v k)
    Inserts v q q := by
  dsimp only
  split
  · exact cont _
  · exact withFreshInserts (finishInserts cont)

theorem requested (p : Policy) (stat : Static v m)
    (active : word v m 880 4 = some 1) (empty : word v m 7032 8 = some 0)
    (atIndex : word v m 6976 8 = some refused) :
    ∃ u, Updated v m u 7032 48 ∧ ∀ {k : Nat → Code} {t}, (∀ a, Inserts v (k a) (k a)) →
      Run v p (if refused = 1 then k 0 else withFresh v (finish v k)) u t →
      Run v p (allocate v k) m t := by
  obtain ⟨u,write,w⟩ := assigned (a := 7032) (x := 48) p stat (by decide) (by decide)
  refine ⟨u,w,?_⟩
  intro k t add next
  have index := (w.keep (b := 6976) (n := 8) (by decide)).wordAt atIndex
  have body : Run v p (attempt v k) u t := Run.read index (branches add) next
  have ready (size : Nat) :
      let q := if size = 0 then seq (assign v 7032 48) (attempt v k) else .stop
      Inserts v q q := by
    dsimp only
    split
    · exact joinInserts (assignInserts ..) (loadInserts (branches add))
    · exact .stop
  unfold allocate
  apply Run.read active
  · intro flag
    split
    · exact .stop
    · exact loadInserts ready
  exact Run.read empty ready (write.thenDo body)

theorem refusedRun (p : Policy) (counts : Counts v m i s)
    (active : word v m 880 4 = some 1) (empty : word v m 7032 8 = some 0)
    (atIndex : word v m 6976 8 = some 1) :
    ∃ u, Updated v m u 7032 48 ∧ ∀ {k : Nat → Code} {t}, (∀ a, Inserts v (k a) (k a)) →
      Run v p (k 0) u t → Run v p (allocate v k) m t :=
  requested p counts.stat active empty atIndex

run_cmd do
  checkNativeProofAxioms ``branches
  checkNativeProofAxioms ``requested
  checkNativeProofAxioms ``refusedRun

end NativeProof.LocalCSecondGrant
