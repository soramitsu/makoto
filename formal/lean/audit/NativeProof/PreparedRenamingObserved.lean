import audit.NativeProof.PreparedRenaming
import audit.NativeProof.PrunedReceiptCases

namespace NativeProof.PreparedRenaming.Observed
open PrunedReceipt.Data MixedDeclarations RawGround EvidenceReplay

private def table (ds : List Decl) := (MixedDeclarations.initialize ds 3).getD (fun _ => none)

theorem correspondence :
    columns sourceDs preparedDs id ∧
    (compare (table sourceDs) (table preparedDs) id 16 sourceClaim preparedClaim).isSome ∧
    hypotheses (table sourceDs) (table preparedDs) id 16 sourceHyps [0,1,2] preparedHyps := by decide

/-- Prove the original pre-abstraction formula from any accepted pruned
receipt for the observed prepared goal and any typed original assignment. -/
theorem original_from_receipt (hints : Scheduler.Hints) (fuel : Nat) (kernel : DirectAffineGoal.Kernel)
    (kf : Nat) (read : Bytes → Option Cert) (expected : Expected) (bytes : Bytes)
    (ok : PrunedReceipt.replaySource preparedDs preparedClaim preparedHyps 16 hints fuel kernel kf
      read expected bytes = some ())
    (rho : Nat → BinderRead.Source α) (typed : Typed sourceDs rho)
    (holds : ∀ p ∈ sourceHyps, DirectFormula.original 16 p (MixedGoal.sourceEnv sourceDs rho) = some (.p true)) :
    DirectFormula.original 16 sourceClaim (MixedGoal.sourceEnv sourceDs rho) = some (.p true) :=
  checked_source _ _ id _ _ _ _ [0,1,2] 16 (table sourceDs) (table preparedDs)
    rfl rfl correspondence.1 correspondence.2.1 correspondence.2.2 _ _ _ _ _ _ _ ok rho typed holds

theorem changed_claim_refused :
    (compare (table sourceDs) (table preparedDs) id 16
      (.infixOp .ge (.infixOp .add (.var 1) (.var 2)) (.int 1)) preparedClaim).isNone := by decide

/-- The concrete weighted certificate suffices for every original assignment
satisfying the original premises of this compiler-observed goal. -/
theorem original_claim (rho : Nat → BinderRead.Source α) (typed : Typed sourceDs rho)
    (holds : ∀ p ∈ sourceHyps, DirectFormula.original 16 p (MixedGoal.sourceEnv sourceDs rho) = some (.p true)) :
    DirectFormula.original 16 sourceClaim (MixedGoal.sourceEnv sourceDs rho) = some (.p true) :=
  original_from_receipt _ _ _ _ _ _ _ PrunedReceipt.Cases.observed_receipt rho typed holds

end NativeProof.PreparedRenaming.Observed
