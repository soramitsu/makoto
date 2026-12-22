import LoanNestedUsed
import LoanActive17
import LoanActive18
import LoanActive19
import LoanActive20
import LoanActive21
import LoanActive22
import LoanActive23
import LoanActive24
import LoanActive25
import LoanActive26
import LoanActive27

namespace Makoto.S1.Bridge.LoanGoals.LoanWeights.Sparse
open Makoto.S1.Loans.Nested.Borrow
open Sequence.Certificates Sequence.Certificates.Link.Combined.Second
open Joint.Combined Joint.Combined.Structured
open Makoto.S1.CoreVC.Native NativeProof
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 60000000

theorem exact_suffix : NestedReceipt.suffix :=
  ⟨valid17,valid18,valid19,valid20,valid21,valid22,valid23,valid24,valid25,valid26,valid27⟩

theorem checked_execution {p : Schema.Program}
    (read : Windows.CoreBytes.Projected (Identity.pack dataCore) Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (r : Nested.Steps.Input) (o : Nat → Choice) :
    Sequence.Entire (Sequence.Demo.atIndex 1) ∧
    Good p 9 13 (argument n r.value) (contract n r.write.value) o :=
  Nested.Steps.use_claims ⟨bound.accepted,exact_suffix⟩ read fit r o

theorem verified {p : Schema.Program}
    (read : Windows.CoreBytes.Projected (Identity.pack dataCore) Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (r : Nested.Steps.Input) (o : Nat → Choice) :
    Bound16 ∧ ArithmeticChecks ∧ (actualInventory ∧ NestedReceipt.suffix) ∧
    Sequence.Entire (Sequence.Demo.atIndex 1) ∧
    Good p 9 13 (argument n r.value) (contract n r.write.value) o :=
  ⟨bound,⟨run17,run18,run19,run20,run21,run22,run23,run24,run25,run26,run27⟩,
    ⟨bound.accepted,exact_suffix⟩,checked_execution read fit r o⟩

theorem wrong_column :
    issued (some (5,Prefix.concrete support17)) active17 ≠ issued sent17 scalar17.weights := by
  rw [host17]
  decide +kernel

theorem wrong_sign :
    issued (some (24,Prefix.concrete [[[1]]])) active18 ≠ issued sent18 scalar18.weights := by
  rw [host18]
  decide +kernel

theorem dropped_branch :
    issued (some (6,Prefix.concrete (support17.take 1))) (active17.take 1) ≠
      issued sent17 scalar17.weights := by
  rw [host17]
  decide +kernel

theorem changed_weight :
    issued (some (6,Prefix.concrete support17)) [[1,2,1],[1,1,1]] ≠ issued sent17 scalar17.weights := by
  rw [host17]
  decide +kernel

#print axioms exact_suffix
#print axioms checked_execution
#print axioms verified
#print axioms wrong_column
#print axioms wrong_sign
#print axioms dropped_branch
#print axioms changed_weight
end Makoto.S1.Bridge.LoanGoals.LoanWeights.Sparse
