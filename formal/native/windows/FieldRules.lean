/- CBV rules for executing instructions with symbolic bytes. The evaluator
   proposes closed arithmetic results by reflexivity. The kernel checks
   those equalities and the applications of the packed-field theorems. -/
import Lean
import Packed

open Lean Meta Sym
namespace Windows

-- Ground arithmetic runs before CBV considers opaque declarations.
-- Leave symbolic arithmetic intact, especially additions of 2^64.
attribute [cbv_opaque] setReg putBits HAnd.hAnd HMod.hMod HAdd.hAdd HSub.hSub
attribute [cbv_eval] getReg_setReg getReg_and readBits_putBits

-- Limit eager allocation to the largest image accepted by loadPE.
private def maxFieldBits : Nat := 65536 * 8

cbv_simproc cbv_eval groundReadBits (readBits _ _ _) := fun e => do
  let_expr readBits n low width := e | return .rfl
  let some n := Sym.getNatValue? n | return .rfl
  let some low := Sym.getNatValue? low | return .rfl
  let some width := Sym.getNatValue? width | return .rfl
  if width > maxFieldBits then return .rfl
  let result ← Sym.share <| toExpr (readBits n low width)
  return .step result (← Sym.mkEqRefl result)

cbv_simproc cbv_eval groundPutBits (putBits _ _ _ _) := fun e => do
  let_expr putBits n low width v := e | return .rfl
  let some n := Sym.getNatValue? n | return .rfl
  let some low := Sym.getNatValue? low | return .rfl
  let some width := Sym.getNatValue? width | return .rfl
  let some v := Sym.getNatValue? v | return .rfl
  if low + width > maxFieldBits then return .rfl
  let result ← Sym.share <| toExpr (putBits n low width v)
  return .step result (← Sym.mkEqRefl result)

-- Keep a symbolic update intact for getReg_setReg. A closed value can instead
-- have its tag and payload evaluated by CBV and the underlying write folded.
cbv_simproc cbv_eval groundSetReg (setReg _ _ _) := fun e => do
  let_expr setReg regs i v := e | return .rfl
  let some _ := Sym.getNatValue? regs | return .rfl
  let some i := Sym.getNatValue? i | return .rfl
  if v.hasFVar || v.hasMVar then return .rfl
  let result ← Sym.share <| mkApp4 (mkConst ``putBits) regs (toExpr (136*i)) (toExpr 136)
    (mkApp (mkConst ``Val.pack) v)
  return .step result (← Sym.mkEqRefl result)

private theorem narrowMod (n b c : Nat) (h : b % c = 0) :
    n % b % c = n % c := Nat.mod_mod_of_dvd n (Nat.dvd_iff_mod_eq_zero.mpr h)

private theorem widenMod (n b c : Nat) (h : c % b = 0) :
    n % b % c = n % b := Nat.mod_mod_of_dvd' (Nat.dvd_iff_mod_eq_zero.mpr h)

cbv_simproc cbv_eval nestedMod (((_ : Nat) % (_ : Nat)) % (_ : Nat)) := fun e => do
  let_expr HMod.hMod _ _ _ _ inner c := e | return .rfl
  let_expr HMod.hMod _ _ _ _ a b := inner | return .rfl
  let some m := Sym.getNatValue? b | return .rfl
  let some k := Sym.getNatValue? c | return .rfl
  let h ← Sym.mkEqRefl <| toExpr 0
  if m % k == 0 then
    let result ← Sym.share <| mkApp2 e.appFn!.appFn! a c
    return .step result (mkApp4 (mkConst ``narrowMod) a b c h)
  if k % m == 0 then
    return .step inner (mkApp4 (mkConst ``widenMod) a b c h)
  return .rfl

private theorem modFin (b : Nat) (x : Fin b) (m : Nat) (h : decide (b ≤ m) = true) :
    x.val % m = x.val := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (of_decide_eq_true h))

cbv_simproc cbv_eval finMod ((_ : Nat) % (_ : Nat)) := fun e => do
  let_expr HMod.hMod _ _ _ _ inner c := e | return .rfl
  let .proj ``Fin 0 x := inner | return .rfl
  let_expr Fin b := ← Sym.inferType x | return .rfl
  let some m := Sym.getNatValue? b | return .rfl
  let some k := Sym.getNatValue? c | return .rfl
  if m > k then return .rfl
  let h ← Sym.mkEqRefl <| toExpr true
  return .step inner (mkApp4 (mkConst ``modFin) b x c h)

-- Numeric spills need no shift through the symbolic packed register.
@[cbv_eval] theorem putNum (mem : Storage) (a size n : Nat) :
    mem.put a size (.num n) =
      ⟨putBits mem.bytes (8*a) (8*size) n,
       putBits mem.tags (8*a) (8*size) ((2^(8*size) - 1) / 255), mem.blockIds⟩ := by
  have payload : (Val.num n).pack >>> 8 = n := by
    rw [Val.pack, Nat.shiftLeft_eq, Nat.mul_comm n, Nat.shiftRight_eq_div_pow,
        Nat.mul_add_div (Nat.two_pow_pos 8)]
    rfl
  unfold Storage.put
  rw [payload]

-- Exercise a preserved lane and a clobbered lane of the same mask, then
-- overwrite the neighboring stack byte without changing the symbolic byte.
example (x : Fin 256) :
    getReg ((setReg (setReg 0 0 (.num x.val)) 1 .heap) &&& (2^136 - 1)) 0 = .num x.val := by cbv

example (x : Fin 256) :
    getReg ((setReg 0 1 (.num x.val)) &&& (2^136 - 1)) 1 = .unknown := by cbv

example (x y : Fin 256) :
    ((Storage.put {} 8 1 (.num x.val)).put 9 1 (.num y.val)).load 8 1 = .num x.val := by cbv

example (x y : Fin 256) :
    (Val.binary .sub (.num x.val) (.num y.val)).low 8 =
      .num ((x.val + 2^64 - y.val) % 256) := by cbv

end Windows
