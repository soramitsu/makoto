import LocalCCleanupReturn
import LocalCErrorReply

/-!
On return from the second refusal, guard 7 short circuits and guard 8
leaves old unchanged. The next two private observations use the same
row and event count, with inside cleared before the end image. The
reply reads the failed request, null grant and both caller flags.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy)
open LocalCPrepare (Static Same Answer clockAt)
open LocalCCleanup (Paired failedGuards failedChecks refusalGuards refusalChecks
  clearInside errorReply)
open LocalCAppend (Returned output sameAnswer)
open LocalCImages (CanOpen imageOut imageSafe)
open LocalCTableInit (Zero zeroReadable)
open LocalCLookupIO (seq)
open LocalCBucketEnd (initializedWord)
open LocalCTest (word)

def failureChecks (v : Visible) (audit : Bool) (n : Nat) :=
  let clear := LocalCInput.put v 880 [0,0,0,0]
  if audit then seq (failedGuards ⟨2,n+n,true,false⟩)
    (seq clear (seq (output ⟨2,n+n,false,false⟩) (failedChecks v)))
  else seq clear (failedChecks v)

def failure (v : Visible) (audit : Bool) (n : Nat) :=
  seq (failureChecks v audit n) (errorReply v audit ⟨2,n+n,false,false⟩)

variable {v : Visible} {m : Memory} {key : List Byte} {n : Nat}

theorem failureOpen (bound : n ≤ 2) (active : Bool) : CanOpen ⟨2,n+n,active,false⟩ :=
  ⟨rfl,by simp,by simp,by change n+n < 2^64; omega⟩

theorem failureChecked (p : Policy) (stat : Static v m) (answer : Answer v m key 0 1 1)
    (table : Zero m 64 96) (request : word v m 7032 8 = some 48)
    (attempt : word v m 6976 8 = some 1) (row : word v m 6960 8 = some 2)
    (active : word v m 880 4 = some 1) (tick : word v m 888 8 = some (n+n)) (bound : n ≤ 2) :
    ∃ z, Returned v m z ∧ Paired v p m z (failureChecks v false n) (failureChecks v true n) := by
  obtain ⟨z,clear,back⟩ := clearInside p stat
  have stay {a len : Nat} (h : a+len ≤ 880 ∨ 884 ≤ a) : Same m z a len :=
    fun _ _ => back.same _ (by omega)
  have before : clockAt m = ⟨2,n+n,true,false⟩ := by
    unfold clockAt
    rw [(initializedWord row).2,(initializedWord tick).2,(initializedWord active).2]
    rfl
  have after : clockAt z = ⟨2,n+n,false,false⟩ := by
    unfold clockAt
    rw [(initializedWord ((stay (by decide)).wordAt row)).2,
      (initializedWord ((stay (by decide)).wordAt tick)).2,(initializedWord back.outside).2]
    rfl
  have checks := refusalChecks p (sameAnswer answer (stay (by decide)))
    ((stay (by decide)).wordAt request) ((stay (by decide)).wordAt attempt)
  refine ⟨z,back,?_⟩
  simp only [failureChecks,Bool.false_eq_true,if_false,if_true,← before,← after]
  apply Paired.before
  · exact fun g => refusalGuards v p m g (by rw [before]; exact failureOpen bound true)
      (by simp [before])
  apply (Paired.retain clear).thenDo
  apply Paired.before _ (Paired.retain checks)
  intro g
  have readable := (stay (a := 64) (len := 96) (by decide)).live (zeroReadable table)
  refine ⟨_,imageSafe v p g (by rw [after];exact failureOpen bound false)
    69 (by decide) (by decide) readable,?_⟩
  intro f same i hi
  simp only [imageOut,LocalCHex.emit,LocalCEvaluation.put,if_neg (show i ≠ 4 by omega),same i hi]

run_cmd do
  checkNativeProofAxioms ``failureOpen
  checkNativeProofAxioms ``failureChecked

end NativeProof.LocalCSecond
