import audit.NativeProof.RawBounds

namespace NativeProof.RawBounds.Cases
open RawGround MixedDeclarations

private def ds : List Decl := [(10,.other),(98,.int)]
private def residue : Raw := .infixOp .mod (.var 98) (.int 8)
private def offset : Raw := .infixOp .mul (.infixOp .sub (.int 7) residue) (.int 8)
private def limits (high : Int) : Raw :=
  .infixOp .and (.infixOp .le (.int 0) offset) (.infixOp .lt offset (.int high))

theorem accepted_conjunction : establish ds 2 16 (limits 64) = true := by decide
theorem refused : establish ds 2 16 (limits 56) = false ∧
    establish ds 2 16 (.infixOp .lt (.infixOp .mod (.var 98) (.int 0)) (.int 8)) = false ∧
    establish [(98,.bool)] 2 16 (limits 64) = false ∧
    establish [(98,.int),(98,.int)] 2 16 (limits 64) = false ∧
    establish ds 2 1 (limits 64) = false := by decide

/-- The tightened claim has a concrete signed integer counterexample even
though the release never allocates the unused first declaration. -/
theorem strict_boundary :
    DirectFormula.original 17 (limits 56)
      (MixedGoal.sourceEnv ds (fun _ => (BinderRead.Source.num 0 : BinderRead.Source Unit))) = some (.p false) := by decide

end NativeProof.RawBounds.Cases
