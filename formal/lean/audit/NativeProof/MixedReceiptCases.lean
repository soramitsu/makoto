import audit.NativeProof.MixedReceipt
import audit.NativeProof.ScopedEqualityCases

namespace NativeProof.MixedReceipt.Cases
open DirectAffineGoal

private def negative : Row := Prefix.rowOf [-1]

example (k : Kernel) (f : Nat) : check k f 0 [] [] = false := rfl
example (k : Kernel) (f : Nat) : check k f 0 [[negative]] [] = false := rfl
example (k : Kernel) (f : Nat) : check k f 0 [[negative]] [[1],[0]] = false := rfl
example (k : Kernel) (f : Nat) : check k f 0 [[negative,negative]] [[1]] = false := rfl
example (k : Kernel) (f : Nat) : check k f 0 [[negative]] [[1,0]] = false := rfl
example (k : Kernel) (f : Nat) : check k f 0 [[negative]] [[BitVec.ofNat 64 (2^63)]] = false := rfl
example (k : Kernel) (f : Nat) : check k f 0 [[fun _ => 2^127]] [[1]] = false := rfl

-- A positive row in the same matrix is harmless only at its original zero
-- weight. Swapping the weights, preserving every dimension, refuses it.
private def opposite := Prefix.rowOf [1]
set_option maxRecDepth 8192 in
theorem weighted_order : check ScopedEquality.Cases.kernel 2048 0 [[negative,opposite]] [[1,0]] = true ∧
    check ScopedEquality.Cases.kernel 2048 0 [[negative,opposite]] [[0,1]] = false := by decide +kernel

end NativeProof.MixedReceipt.Cases

