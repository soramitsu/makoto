import LocalOutputRoute
import LocalSubmissionLines

/-!
Two projections of the trace are read separately. A successful receipt
matches the individual observer invocations to the readbacks, checks
the live file binding on each call, and reconstructs the same journal
as the five-file proof. The inputs still come from the C harness.
-/
namespace NativeProof.LocalSubmission
open LocalSubmissionRead (route)
open LocalOutputRoute (binding tag handle opcode)
open LocalSubmissionLines (check empty completions)

structure Verified (calls hooks js : List Nat) (f : LocalProcess.Files)
    (r : LocalProcess.Run) : Prop where
  agreement : hooks = calls
  routes : LocalOutputRoute.Verified (calls.map route)
  replay : check calls empty js = true
  result : LocalOutput.Verified js f r
  order : completions calls = LocalOutputPlan.schedule r.base.isSome
  journal : ∀ other, check calls empty other = true ↔ other = js

theorem verify {calls hooks js : List Nat} {f : LocalProcess.Files} {r : LocalProcess.Run}
    (eq : hooks = calls) (valid : LocalOutputRoute.check (calls.map route) = true)
    (matchLines : check calls empty js = true) (seen : LocalOutput.Verified js f r) :
    Verified calls hooks js f r := by
  refine ⟨eq, LocalOutputRoute.verify valid, matchLines, seen,
    (LocalSubmissionLines.order matchLines).symm.trans seen.order, ?_⟩
  intro other
  exact ⟨fun ok => LocalSubmissionLines.unique ok matchLines,
    fun same => same.symm ▸ matchLines⟩

-- The observation at the same ordinal agrees down to the payload.
-- Its handle has a unique current binding before this operation.
theorem writeAt {pre post hooks js : List Nat} {f : LocalProcess.Files}
    {r : LocalProcess.Run} {n : Nat}
    (ok : Verified (pre ++ n :: post) hooks js f r) (write : opcode (route n) = 2) :
    hooks[pre.length]? = some n ∧
    binding (pre.map route) (handle (route n)) = some (tag (route n)) ∧
    ∀ h, binding (pre.map route) h = some (tag (route n)) → h = handle (route n) := by
  refine ⟨?_, LocalOutputRoute.routed ok.routes (post := post.map route)
    (by rw [List.map_append, List.map_cons]) write⟩
  rw [ok.agreement, List.getElem?_append_right (by omega), Nat.sub_self]
  rfl

-- This applies even to a split, duplicate or delayed observer invocation
-- that leaves the file bytes and the entire completed journal intact.
theorem changed {calls hooks js other : List Nat} {f : LocalProcess.Files}
    {r : LocalProcess.Run} (ok : Verified calls hooks js f r) (edit : other ≠ hooks) :
    ¬ Verified calls other js f r :=
  fun again => edit (again.agreement.trans ok.agreement.symm)

run_cmd do
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``writeAt
  checkNativeProofAxioms ``changed

end NativeProof.LocalSubmission
