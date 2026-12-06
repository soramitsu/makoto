import audit.NativeProof.LengthMinimumReceipt

namespace NativeProof.LengthBoundCases
open RawGround LengthBoundReceipt

private def len (id : Nat) : Raw := .app (.const "Makoto.Seq.len") [.var id]
private def p : Raw := .infixOp .eq (len 24) (.int 8)
private def below (i : Int) (id : Nat) : Raw := .infixOp .lt (.int i) (len id)
private def inside (lower upper : Int) (id : Nat) : Raw :=
  .infixOp .and (.infixOp .le (.int 0) (.int lower)) (below upper id)

theorem exact_index : establish p (inside 7 7 24) = true := by decide
theorem bare_upper : establish p (below 7 24) = true := by decide

theorem no_wrong_column (k fuel e bytes) :
    replay p (below 7 25) k fuel e bytes = none := rejected _ _ _ _ _ _ (by decide)
theorem no_past_end (k fuel e bytes) :
    replay p (inside 8 8 24) k fuel e bytes = none := rejected _ _ _ _ _ _ (by decide)
theorem no_negative_index : establish p (inside (-1) (-1) 24) = false := by decide
theorem no_mismatched_guard : establish p (inside 0 7 24) = false := by decide
theorem exact_function_name : establish p (.infixOp .lt (.int 0) (.app (.const "Other.len") [.var 24])) = false :=
  by decide

/-- The fixed array contains eight bytes, and the other declaration contains none. -/
private def model (id : Nat) : Int :=
  Makoto.Seq.len (if id = 24 then List.replicate 8 (0 : Int) else [])

theorem counterexamples : premise p model ∧ ¬conclusion (below 7 25) model ∧
    ¬conclusion (inside 8 8 24) model ∧ ¬conclusion (inside (-1) (-1) 24) model := by
  change (8 : Int) = 8 ∧ ¬((false = true → (0 : Int) ≤ 7) ∧ (7 : Int) < 0) ∧
    ¬((true = true → (0 : Int) ≤ 8) ∧ (8 : Int) < 8) ∧
    ¬((true = true → (0 : Int) ≤ -1) ∧ (-1 : Int) < 8)
  decide

private def minLen : Raw := .infixOp .ge (len 24) (.int 8)
private def flipped : Raw := .infixOp .le (.int 8) (len 24)

theorem both_minimum_spellings :
    establish (LengthMinimumReceipt.atMinimum minLen) (below 7 24) = true ∧
    establish (LengthMinimumReceipt.atMinimum flipped) (below 7 24) = true := by decide

theorem an_upper_bound_is_insufficient :
    establish (LengthMinimumReceipt.atMinimum (.infixOp .le (len 24) (.int 8))) (below 7 24) = false :=
  by decide

theorem minimum_endpoint (k fuel e bytes) :
    replay (LengthMinimumReceipt.atMinimum minLen) (below 8 24) k fuel e bytes = none :=
  rejected _ _ _ _ _ _ (by decide)

theorem minimum_is_attainable :
    LengthMinimumReceipt.given minLen model ∧ ¬conclusion (below 8 24) model := by
  change (8 : Int) ≤ 8 ∧ ¬((false = true → (0 : Int) ≤ 8) ∧ (8 : Int) < 8)
  decide

end NativeProof.LengthBoundCases
