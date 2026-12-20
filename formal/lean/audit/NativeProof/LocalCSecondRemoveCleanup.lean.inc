import LocalCSecondRemoveDrop
import LocalCSecondRemoveQuery
import LocalCSecondRemoveResult

/-!
At the caller's !insert test the guard returns one. Check the
still-live incoming bytes, then dispose of the borrowed descriptor.
The status report precedes this fragment and stdout follows it.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Inserts chain sequence)
open LocalCGuardLog (guardParts localGuard guardSafe)
open LocalCCleanup (Paired keepText select)
open LocalCLookupIO (seq appendEval)
open LocalCHash (load loadInserts loadEval)
open LocalCImages (Code)
open LocalCTest (word)

def cleanup (v : Visible) (key : List Byte) (rev audit : Bool) :=
  let branch := select (seq (checkBytes v rev) (vector v key audit))
  load v 216 8 fun ins =>
    let on : Int := if ins = 0 then 1 else 0
    if audit then chain branch (localGuard (time key false) 10 on) else branch on

variable {v : Visible} {m u z : Memory} {base a b rows r : Nat} {key : List Byte}

theorem cleaned (p : Policy) (rev : Bool) (s : Returned v m u base a b rows r key) :
    ∃ z, Paired v p u z (cleanup v key rev false) (cleanup v key rev true) ∧
      Result v m z base a key := by
  obtain ⟨t,check,ok⟩ := checkedQuery p rev s
  obtain ⟨z,drop,done⟩ := dropped p s ok
  have body := (Paired.retain check).thenDo drop
  let q := fun audit => seq (checkBytes v rev) (vector v key audit)
  have now := live key false
  have row : (time key false).row ≤ 35 := by simp [time]
  refine ⟨z,⟨?_,?_⟩,result s done⟩
  · have branch : ∀ x, Inserts v (select (q false) x) (select (q true) x) := by
      intro x
      unfold select
      split
      · exact .done
      · exact body.inserted
    unfold cleanup
    apply loadInserts
    intro n
    have yes : (if n = 0 then (1 : Int) else 0) = 0 ∨
        (if n = 0 then (1 : Int) else 0) = 1 := by split <;> simp
    have log := guardSafe v p u LocalStdioEffects.initial now row (site := 10) (by decide) yes
    exact sequence (k := select (q false)) (l := select (q true)) log.inserted branch
  intro f g io
  have log := guardSafe v p u g now row (site := 10) (x := 1) (by decide) (.inr rfl)
  obtain ⟨h,es,same,left,right⟩ := body.exec f _
    (keepText (p := p) (ps := guardParts (time key false) 10 1) io)
  have flag : word v u 216 8 = some 0 := s.ready.flag
  unfold cleanup
  refine ⟨h,LocalCHash.readEvent u 216 8 :: es,same,?_,?_⟩
  · apply loadEval flag
    exact left
  apply loadEval flag
  exact appendEval (k := select (q true)) log.run right

run_cmd do
  checkNativeProofAxioms ``cleaned

end NativeProof.LocalCSecond.Remove
