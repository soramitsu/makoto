import LocalCDirectLookup
import LocalCDecision

/-!
The test executes after a struct initialization. The comparison bounds
come from both actual payloads on the path reaching the call. Neither a
mismatched length nor an empty key requires an address for the query data.
-/
namespace NativeProof.LocalCDecision
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Tree Policy Files Inserts Eval)
open LocalCGuardLog (Lookup Difference)
open LocalCTransferLog (Clock)
open LocalCAggregate (saved)
open LocalCCandidate (metadata)
open LocalCLoggedLookup
open LocalCTest

variable {v : Visible} {m : Memory} {i index src dst q : Nat}
  {c : Clock} {live : Bool} {delta : Difference}

-- Insertion is structural. Project it at a memory with no successful
-- operands so no caller address condition is imposed by that projection.
theorem inserted (v : Visible) (p : Policy) (o : Order) (ok : Lookup c live)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0) (i dst q : Nat) :
    Inserts v (run v o (erase (lookup i dst q))) (expression v o c live delta i dst q) := by
  have never : Ends v (fun _ => .freed) (.load dst 8) (.load q 8) (.load (dst+8) 8) := by
    intro a b n first
    have dead : (LocalCFrame.window (fun _ => .freed) ⟨dst,8⟩).all LocalCFrame.initialized = false := rfl
    simp [operand, word, bytes, dead] at first
  exact (refineLookup p o ok different never).inserted

theorem ends (env : Input v m i index src dst q) (reach : Compared m src q) :
    Ends v (saved m src dst) (.load dst 8) (.load q 8) (.load (dst+8) 8) := by
  obtain ⟨_, pl, xl, pr, _⟩ := fields env
  intro a b n l r x _
  simp only [operand, pl, pr, xl, Option.some.injEq] at l r x
  subst a b n
  exact ⟨env.pay.bound, by rw [reach.1]; exact (env.right reach).1.bound⟩

theorem execute (p : Policy) (f : Files) (o : Order) (ok : Lookup c live)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0) (env : Input v m i index src dst q) :
    let u := saved m src dst
    ∃ g es, Eval p (expression v o c live delta i dst q) u f (data m src == data m q) u g es := by
  by_cases reach : Compared m src q
  · exact (refineLookup p o ok different (ends env reach)).exec _ (decision env) f
  obtain ⟨idx, _, xl, _, xr⟩ := fields env
  let u := saved m src dst
  let slot := Scalar.load i 8
  let l := Scalar.load (dst+8) 8
  let r := Scalar.load (q+8) 8
  have hi := env.bound
  have hx := env.head.checked.1
  have hy := env.query.checked.1
  have step := predStep 1 slot l r ok (bare v p u o (.eq l r))
  have first : result v u (.predicate 1 slot l r (.eq l r)) =
      some ((metadata m src).len == (metadata m q).len) := by
    simp [u, slot, l, r, result, operand, idx, xl, xr, predicateOK, hi, hx, hy]
  obtain ⟨g, es, ran⟩ := step.exec _ first f
  unfold expression branch
  dsimp only
  by_cases eq : (metadata m src).len = (metadata m q).len
  · have empty : (metadata m src).len = 0 := Classical.byContradiction fun h => reach ⟨eq,h⟩
    have zero := eq.symm.trans empty
    have last := predStep 2 slot l r ok (neg (bare v p u o (.truth l)))
    have second : result v u (.predicate 2 slot l r (.neg (.truth l))) = some true := by
      simp [u, slot, l, r, result, operand, idx, xl, xr, predicateOK, hi, empty, zero]
    obtain ⟨out, ns, again⟩ := last.exec _ second g
    rw [show (data m src == data m q) = true by simp [data, LocalCFrame.window, empty, zero]]
    rw [show ((metadata m src).len == (metadata m q).len) = true by simp [eq]] at ran
    refine ⟨out, es ++ (ns ++ []), LocalCLookupIO.appendEval ran ?_⟩
    exact LocalCLookupIO.appendEval again .done
  · have ne : data m src ≠ data m q := by
      intro same
      apply eq
      simpa [data, LocalCFrame.window] using congrArg List.length same
    rw [show (data m src == data m q) = false by simp [ne]]
    rw [show ((metadata m src).len == (metadata m q).len) = false by simp [eq]] at ran
    exact ⟨g, es ++ [], LocalCLookupIO.appendEval ran .done⟩

run_cmd do
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``ends
  checkNativeProofAxioms ``execute

end NativeProof.LocalCDecision
