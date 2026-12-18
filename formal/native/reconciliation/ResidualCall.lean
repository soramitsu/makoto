import ResidualExecution
import ResidualLocations
import ResidualPhysicalAgreement

namespace NiuePay.A64.Residual.Execution
open NiuePay.Batch Bytes Arguments
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem same (m : Memory) (x : Registers) (sp : Word) :
    call Physical.addressed m x sp = call machine m x sp := by
  have runs (n : Lengths) (s : Totals) (b : Bases) :
      run Physical.addressed n s m b = run machine n s m b := by
    exact congrArg (fun f : Word → Option (Outcome Totals) => (sample n m b).bind f)
      (funext (Physical.agreement n s (read m b)))
  unfold call
  simp only [runs]

/-- The return registers, byte stores and typed source agree for
every call satisfying the memory contract, including malformed shapes. -/
theorem linked {m : Memory} {x : Registers} {sp last : Word} {a : Inputs}
    {s : Totals} {data : Data} (abi : Convention m x sp last a)
    (layout : Stores.Layout m (x 0) sp s a.bases a.lengths data) :
    (∀ vec, let l := Arguments.layout x vec sp last a
            Physical.Fits l ∧ Physical.slot l.bottom 68 = sp) ∧
    ∃ result : Stores.ResultBytes,
      call Physical.addressed m x sp = some (result.out, result) ∧
      AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) a.lengths s data =
        some result.out ∧
      BatchPost a.lengths s (AdaptiveBatch.rows data 0 a.lengths.kind.toNat) result.out ∧
      Stores.Published m (x 0) sp a.bases a.lengths data result ∧
      decode result.after x sp = some a := by
  refine ⟨placement abi layout.opening, ?_⟩
  rw [same]
  exact batch abi layout

#print axioms same
#print axioms linked
end NiuePay.A64.Residual.Execution
