import CoreVCNativeShortWire
/-! The sufficient condition excludes malformed data and exhausted budgets.
It deliberately declines wide words, even if the ordinary interpreter
could accept them. -/
namespace NativeProof.ShortReplay.Controls
open EvidenceReplay MatrixWire

private def invalidSign : Input :=
  ⟨[2,1,0],[1],1,by decide,by decide,by decide,rfl,by simp,by simp⟩

theorem arithmetic :
    quick 151 [[-1,0]] [1] = true ∧
    quick 151 [[1,0]] [1] = false ∧
    quick 151 [[-1,1]] [1] = false ∧
    quick 151 [[-1,0]] [0] = false ∧
    quick 151 [[-1,0],[1]] [1,1] = false ∧
    check invalidSign 1 0 = false := by decide +kernel

theorem limits :
    quick 150 [[-1,0]] [1] = false ∧
    quick 151 [[-1,0]] [65536] = false ∧
    quick 151 [[-4294967296,0]] [1] = false ∧
    quick 151 [[-18446744073709551616,0]] [1] = false := by decide +kernel

theorem actual (k : DirectAffineGoal.Kernel) :
    MixedReceipt.invoke k 151 [[-1,0]] [1] = true :=
  successful k _ _ _ arithmetic.1

#print axioms arithmetic
#print axioms limits
#print axioms actual
end NativeProof.ShortReplay.Controls
