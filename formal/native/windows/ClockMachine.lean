/- Execute the Clang 20.1.8 /2 clock functions directly from COFF section bytes.
   scheduler.sh clocks checks all six sections and their relocation records. -/
import Symbolic
import ClockContracts

namespace Windows.ClockMachine
open ClockContracts

inductive Clock where
  | steady | ms | seconds
  deriving DecidableEq

-- Packed little endian, with all COFF relocation fields still zero.
def codeSection : Bool → Clock → Nat × Nat
  | false, .steady => (28, 0xc328c48348c821487fffffffffffffffb9480000000015ff28ec8348)
  | false, .ms => (52, 0xc328c48348d00148fffff568cf499800b8480beac148202464f748346dc5d63886594bb8480000000015ff20244c8d4828ec8348)
  | false, .seconds => (52, 0xc328c48348d00148fffffffd49ef6f00b84817eac148202464f748d6bf94d5e57a42bdb8480000000015ff20244c8d4828ec8348)
  | true, .steady => (28, 0xd65f03c0f84107fe9240f800d63f0100f940010890000008f81f0ffe)
  | true, .ms => (68, 0xd65f03c0f84107fe8b482d20f2dead09f2b9e929928cffe99bc97d08f2e68da9f2d8bac9f2a710c9f94007e8d28b2969d63f0100f9400108910023e090000008f81f0ffe)
  | true, .seconds => (68, 0xd65f03c0f84107fe8b485d20f2dfffa9f2a93de992921fe99bc97d08f2fad7e9f2d29aa9f2bcaf49f94007e8d28857a9d63f0100f9400108910023e090000008f81f0ffe)

private def base := 0x140001000
private def slot := base + 0x2200
private def imported := 0x7ff800000000
private def caller := base + 0x1000

-- One test layout. REL32 relative to the next instruction on x64.
-- On A64 use ADRP (+2 pages) and LDR X8 ([X8,#0x200]).
def image (arm : Bool) (clock : Clock) : Image :=
  let (size, body) := codeSection arm clock
  let fixup := if arm then
      let ldr := if clock = .steady then 8 else 12
      (0x40000000 <<< 32) + (64 <<< (8 * ldr + 10))
    else
      let rel := if clock = .steady then 6 else 11
      (slot - (base + rel + 4)) <<< (8 * rel)
  ⟨arm, base, base, fetch arm base size (body + fixup), [], [(slot, .image imported)], {}⟩

private def entry (p : Image) : State :=
  let s := initial p
  if p.arm then {s with regs := setReg s.regs 30 (.image caller)}
  else {s with regs := setReg s.regs 4 (.stack 4040), stack := s.stack.put 4040 8 (.image caller)}

private def instructions (p : Image) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => do
    let .image pc := s.pc | none
    instructions p n (← execute p s (← p.code pc))

-- Assume a synchronous Windows call and a single OS sample. Check the
-- caller's alignment, x64 shadow space and the output pointer before
-- writing FILETIME. No incoming general register except SP survives.
private def supply (p : Image) (clock : Clock) (s : State) (ticks : Nat) : Option State := do
  guard (s.pc = .image imported)
  let sp ← s.sp p
  guard (sp = (if p.arm then 4080 else 3992))
  let ret ← if p.arm then some (getReg s.regs 30) else load p s (.stack sp) 8
  let top := if p.arm then sp else sp + 8
  let stack := if p.arm then s.stack else s.stack.clear sp (sp+40)
  let regs := setReg 0 p.sp (.stack top)
  let t := { s with pc := ret, regs, stack }
  if clock = .steady then
    return { t with regs := setReg regs 0 (.num ticks) }
  let dst := getReg s.regs (if p.arm then 0 else 1)
  guard (dst = .stack (if p.arm then 4088 else 4032))
  store p t dst 8 (.num ticks)

/-- Execute from the function entry through RET, checking the caller's
    saved return address and the post-return stack pointer. -/
def observe (arm : Bool) (clock : Clock) (ticks : Nat) : Option Nat := do
  let p := image arm clock
  let before := if arm then 4 else 2
  let after := if clock = .steady then (if arm then 3 else 4) else (if arm then 12 else 7)
  let s ← instructions p (if clock = .steady then before else before+1) (entry p)
  let t ← instructions p after (← supply p clock s ticks)
  guard (t.pc = .image caller ∧ (← t.sp p) = (if arm then 4096 else 4048))
  (getReg t.regs 0).number

set_option maxHeartbeats 4000000
set_option maxRecDepth 90000

@[cbv_eval] private theorem mask (n : Nat) :
    n &&& 9223372036854775807 = n % 9223372036854775808 :=
  Nat.and_two_pow_sub_one_eq_mod n 63

@[cbv_eval] private theorem shift (n k : Nat) :
    n >>> k = n / 2^k := Nat.shiftRight_eq_div_pow n k

theorem steady (arm : Bool) (ticks : Fin (2^64)) :
    observe arm .steady ticks.val = some (steadyMs ticks.val) := by
  cases arm <;> cbv

-- Clang implements these two constant divisions by taking a high product
-- and shifting it right. Reduce each ISA to arithmetic separately, prove
-- the intermediate register truncations exact, then discharge the floor
-- identities over the entire 64-bit input range.
private theorem raw_ms (arm : Bool) (ticks : Fin (2^64)) :
    observe arm .ms ticks.val = some ((ticks.val / 10000 + 18446732429235951616) % 2^64) := by
  have fit := ticks.isLt
  conv at fit => lhs; cbv
  cases arm
  all_goals
    conv => lhs; cbv
    conv => rhs; cbv
    apply congrArg some
    rw [Nat.add_comm]
    congr 2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.div_div_eq_div_mul]
    omega

private theorem raw_seconds (arm : Bool) (ticks : Fin (2^64)) :
    observe arm .seconds ticks.val = some ((ticks.val / 10000000 + 18446744062065078016) % 2^64) := by
  have fit := ticks.isLt
  conv at fit => lhs; cbv
  cases arm
  all_goals
    conv => lhs; cbv
    conv => rhs; cbv
    apply congrArg some
    rw [Nat.add_comm]
    congr 2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.div_div_eq_div_mul]
    omega

def signedValue (bits : Nat) : Int :=
  if bits < 2^63 then ↑bits else ↑bits - 2^64

theorem ms (arm : Bool) (ticks : Fin (2^64)) :
    (observe arm .ms ticks.val).map signedValue = some (unixMs ticks.val) := by
  rw [raw_ms, Option.map_some]
  refine congrArg some ?_
  unfold signedValue unixMs epoch
  split <;> omega

theorem seconds (arm : Bool) (ticks : Fin (2^64)) :
    (observe arm .seconds ticks.val).map signedValue = some (unixSeconds ticks.val) := by
  rw [raw_seconds, Option.map_some]
  refine congrArg some ?_
  unfold signedValue unixSeconds epoch
  split <;> omega

end Windows.ClockMachine
