import audit.NativeProof.LengthBoundReceipt

namespace NativeProof.LengthMinimumReceipt
open RawGround LengthBoundReceipt EvidenceReplay

/-- Evaluate the candidate at the minimum permitted length. The actual
array may be longer. All supported conclusions are monotone in its length. -/
def atMinimum : Raw → Raw
  | .infixOp .ge lhs (.int n) => .infixOp .eq lhs (.int n)
  | .infixOp .le (.int n) rhs => .infixOp .eq rhs (.int n)
  | _ => .unsupported

def given (p : Raw) (lengths : Nat → Int) : Prop :=
  match fact (atMinimum p) with | some (id,n) => n ≤ lengths id | none => False

private theorem monotone (g : Raw) (small large : Nat → Int)
    (le : ∀ id, small id ≤ large id) (ok : conclusion g small) : conclusion g large := by
  cases h : index g with
  | none => simp [conclusion,h] at ok
  | some i =>
    have atSmall : i.holds (small i.binder) := by simpa [conclusion,h] using ok
    have atLarge : i.holds (large i.binder) := ⟨atSmall.1,Int.lt_of_lt_of_le atSmall.2 (le _)⟩
    simpa [conclusion,h] using atLarge

theorem verified (p g : Raw) (kernel : DirectAffineGoal.Kernel) (fuel : Nat)
    (e : Expected) (bytes : Bytes)
    (ok : replay (atMinimum p) g kernel fuel e bytes = some ())
    (lengths : Nat → Int) (known : given p lengths) : conclusion g lengths := by
  cases h : fact (atMinimum p) with
  | none => simp [given,h] at known
  | some pair =>
    obtain ⟨id,n⟩ := pair
    let small := fun j => if j = id then n else lengths j
    have atLeast : n ≤ lengths id := by simpa [given,h] using known
    have fixed : premise (atMinimum p) small := by simp [premise,h,small]
    apply monotone g small lengths _ (LengthBoundReceipt.verified _ _ _ _ _ _ ok small fixed)
    intro j
    by_cases same : j = id
    · simpa [small,same] using atLeast
    · simp [small,same]

end NativeProof.LengthMinimumReceipt
