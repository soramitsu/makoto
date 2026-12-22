import CarryBodyChecked
import SailAddSites

/-! Use the actual body reductions at each abstract ALU call.
These theorems retain SailAddition's projected caller conventions
for SP, XZR, flag writes and register numbering. -/
namespace NiuePay.CarryBody
open RetailDecode (Registers Memory Effect field cut xreg putX)
open Trajectory.Dispatch (Origin)
open SailAddition (Plan)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def compiled : Origin → Bool
  | .sail => false
  | .generated => true

def alu (o : Origin) (wide : Bool) (x y ci : Nat) (minus : Bool) :=
  call (compiled o) (if wide then 64 else 32) x y ci minus

theorem aluEq (o : Origin) (wide : Bool) (x y ci : Nat) (minus : Bool) (one : ci ≤ 1) :
    alu o wide x y ci minus = some (SailAddition.alu wide x y ci minus) := by
  rw [SailAddition.implemented _ _ _ _ _ one]
  cases wide
  · exact implements _ 31 x y ci minus one
  · exact implements _ 63 x y ci minus one

def writes (o : Origin) (r : Registers) : Plan → Option (List (Nat × Nat))
  | .imm d n v flags sub wide => do
    let z ← alu o wide (r n) v sub.toNat sub
    return if flags then (32,z.2)::putX d z.1 else [(d,z.1)]
  | .reg d n m flags sub wide useCarry => do
    let input := if useCarry then field (r 32) 1 1 else sub.toNat
    let z ← alu o wide (xreg r n) (xreg r m) input sub
    return if flags then (32,z.2)::putX d z.1 else putX d z.1

theorem sites (o : Origin) (r : Registers) (p : Plan) :
    writes o r p = some (SailAddition.writes r p) := by
  cases p with
  | imm d n v flags sub wide =>
    have low : sub.toNat ≤ 1 := by cases sub <;> decide
    rw [writes,aluEq _ _ _ _ _ _ low]
    rfl
  | reg d n m flags sub wide useCarry =>
    have low : (if useCarry then field (r 32) 1 1 else sub.toNat) ≤ 1 := by
      split
      · rw [field,SailControl.trunc]
        exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2^1))
      · cases sub <;> decide
    rw [writes,aluEq _ _ _ _ _ _ low]
    rfl

def handler (o : Origin) (r : Registers) (pc w : Nat) : Option Effect := do
  let p ← SailAddition.decoded o w
  return ⟨cut (pc+4) 64,← writes o r p,none⟩

theorem handlerEq (o : Origin) (r : Registers) (pc w : Nat) :
    handler o r pc w = SailAddition.handler o r pc w := by
  simp only [handler,sites,SailAddition.handler]
  cases SailAddition.decoded o w <;> rfl

theorem agreesHandler {pc w : Nat} (site : (pc,w) ∈ HiddenRegisters.sites)
    (h : SailAddition.chosen w = true) (o : Origin) (r : Registers) (m : Memory) :
    handler o r pc w = RetailDecode.execute r m pc w := by
  rw [handlerEq,SailAddition.agrees site h]

#print axioms aluEq
#print axioms sites
#print axioms handlerEq
#print axioms agreesHandler
end NiuePay.CarryBody
