/- Proof-producing evaluation of the linked entry with symbolic input.
   Decode closed instruction fetches by reflexivity. For a symbolic branch
   use a proof of the comparison, or keep the conditional in the result. -/
import FieldRules
import PE

open Lean Meta Sym
namespace Windows

-- The stack and nonvolatile masks exceed the default exponent limit.
cbv_simproc cbv_eval bigPower ((_ : Nat) ^ (_ : Nat)) :=
  Sym.Simp.evalGround { maxExponent := 65536 * 8 }

-- The packed fields can contain symbolic bytes. Keep operations on them
-- intact for FieldRules and omega instead of unfolding Nat recursion.
attribute [cbv_opaque] HDiv.hDiv HMul.hMul HShiftLeft.hShiftLeft HShiftRight.hShiftRight
  HXor.hXor LT.lt Nat.decLt Nat.decLe

deriving instance ToExpr for API
deriving instance ToExpr for Val
deriving instance ToExpr for Op
deriving instance ToExpr for Expr
deriving instance ToExpr for Effect
deriving instance ToExpr for Insn
cbv_simproc cbv_eval fastFetch (fetch _ _ _ _ _) := fun e => do
  let_expr fetch a lo len txt addr := e | return .rfl
  let some base := Sym.getNatValue? lo | return .rfl
  let some size := Sym.getNatValue? len | return .rfl
  let some code := Sym.getNatValue? txt | return .rfl
  let some pc := Sym.getNatValue? addr | return .rfl
  if !(a.isConstOf ``Bool.true || a.isConstOf ``Bool.false) then return .rfl
  let arm := a.isConstOf ``Bool.true
  let some insn := fetch arm base size code pc | return .rfl
  let val := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Insn) (toExpr insn)
  return .step (← shareCommon val) (← Sym.mkEqRefl val)

-- Packed numbers have an eight-bit tag. Even a comparison with an
-- undetermined outcome produces a one-bit value that fits the payload.
@[cbv_eval] theorem packedShift (n : Nat) : n <<< 8 = n * 256 := by
  rw [Nat.shiftLeft_eq]

@[cbv_eval] theorem packedFlag (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : Nat) * 256 + 1 < 87112285931760246646623899502532662132736) = True := by
  split <;> decide

@[cbv_eval] theorem byteMask (n : Nat) : n &&& 255 = n % 256 :=
  Nat.and_two_pow_sub_one_eq_mod n 8

private def arithmetic (p : Lean.Expr) : MetaM Lean.Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar p
  if let some m ← g.mvarId!.falseOrByContra then
    m.withContext do
      Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList m
  instantiateMVars g

private def compareNat : Sym.Simp.Simproc := fun e => do
  if !e.hasFVar then return .rfl
  try
    let pf ← arithmetic e
    return .step (← Sym.share <| mkConst ``True) (← mkEqTrue pf)
  catch _ =>
    try
      let pf ← arithmetic (mkNot e)
      return .step (← Sym.share <| mkConst ``False) (← mkEqFalse pf)
    catch _ =>
      return .rfl

cbv_simproc cbv_eval lessNat ((_ : Nat) < _) := compareNat
cbv_simproc cbv_eval equalsNat ((_ : Nat) = _) := compareNat

end Windows
