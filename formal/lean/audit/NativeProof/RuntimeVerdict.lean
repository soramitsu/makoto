import audit.NativeProof.RuntimeMachine
import audit.NativeProof.HostMatrix

/-! End-to-end matrix checking in the source-matched model. Inputs are the
original signed i128 rows and u64 weights, before conversion to call words. -/
namespace NativeProof.RuntimeVerdict
open RuntimeTrace RuntimeMachine HostMatrixSource CoreExec

def check (p : Program) (height depth gas id : Nat) (rows : List (List Coeff)) (ws : List Weight) :
    Option Bool :=
  match build rows ws with
  | .reject => some false
  | .limit => none
  | .invoke cells weights columns =>
    (invoke p height depth gas id [.words cells,.words weights,.number .size columns] none).map Report.verdict

theorem sound (p : Program) (height depth gas id aid pid gid : Nat)
    (entry : erased p id=some (Matrix.compiled aid pid gid)) (adder : erased p aid=some Addition.compiled)
    (product : erased p pid=some (Product.compiled aid)) (cmp : erased p gid=some Comparison.compiled)
    (rows : List (List Coeff)) (ws : List Weight) (xs : List Int)
    (width : ∀ r ∈ rows, r.length=xs.length+1)
    (accepted : check p height depth gas id rows ws = some true) :
    ¬ (∀ r ∈ rows, 0 ≤ value (HostMatrix.sourceRow r) xs) := by
  cases called : build rows ws with
  | reject | limit => simp [check,called] at accepted
  | invoke data weights cols =>
    cases computed : invoke p height depth gas id [.words data,.words weights,.number .size cols] none with
    | none => simp [check,called,computed] at accepted
    | some report =>
      have yes : report.verdict = true := by simpa [check,called,computed] using accepted
      obtain ⟨fuel,ok⟩ := invoke_sound _ _ _ _ _ _ _ _ computed yes
      have dimensions : xs.length+1=cols := by
        cases rows with
        | nil => cases called
        | cons first rest =>
          have h := (HostMatrix.dispatch _ _ called).2.2.2.1 first (by simp)
          exact (width first (by simp)).symm.trans h
      exact HostMatrix.signed _ _ _ _ _ fuel entry adder product cmp rows ws data weights cols
        called xs dimensions ok

/-- The concrete release resource configuration and an evaluator height
covering every typed trace within the step bound of the driver. -/
def defaultCheck (p : Program) (id : Nat) (rows : List (List Coeff)) (ws : List Weight) : Option Bool :=
  check p (2*RuntimeEntry.maxSteps+1) RuntimeEntry.maxDepth RuntimeEntry.maxSteps id rows ws

end NativeProof.RuntimeVerdict
