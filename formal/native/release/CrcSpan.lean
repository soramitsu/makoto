import Std

/-! Refine the release slice wrapper on Core's valid-span domain.
The caller supplies a readable descriptor, a stable nonwrapping loan and the
Darwin ABI. Neither reachable path changes SP, LR or the caller's memory. -/
namespace Norito.Native.ReleaseCrc

def branchTarget (pc w shift width : Nat) : Option Nat := do
  let imm := (w >>> shift) % (2^width)
  let off : Int := if imm < 2^(width-1) then imm else (imm : Int) - (2^width : Nat)
  let target := (pc : Int) + off * 4
  guard (0 ≤ target)
  return target.toNat

/-- Decode SUBS end,start, both B.LS targets, the slice descriptor load,
the empty return, and the argument setup and B at the nonempty tail call. -/
def decode (code : Array Nat) (pc : Nat) : Option Nat := do
  guard ((← code[0]?) == 0xeb010048)
  let emptyBranch ← code[1]?
  guard (emptyBranch &&& 0xff00001f == 0x54000009)
  guard ((← code[2]?) == 0xa9402809 && (← code[3]?) == 0xeb0a005f)
  let validBranch ← code[4]?
  guard (validBranch &&& 0xff00001f == 0x54000009)
  let empty ← branchTarget (pc+4) emptyBranch 5 19
  let valid ← branchTarget (pc+16) validBranch 5 19
  guard (pc ≤ empty && pc ≤ valid)
  let i := (empty-pc)/4
  let j := (valid-pc)/4
  guard ((← code[i]?) == 0xd2800000 && (← code[i+1]?) == 0xd65f03c0)
  guard ((← code[j]?) == 0x8b010121 && (← code[j+1]?) == 0xd2800000 &&
         (← code[j+2]?) == 0xaa0803e2)
  let tail ← code[j+3]?
  guard (tail &&& 0xfc000000 == 0x14000000)
  branchTarget (valid+12) tail 0 26

inductive Outcome | returned (crc : Nat) | tail (pc dst src count : Nat)
  deriving DecidableEq

/-- X8 is end-start. B.LS after SUBS admits the empty path on valid ordered
spans. LDP supplies the base and size for the second unsigned comparison. -/
def exec (code : Array Nat) (pc base lo hi size : Nat) : Option Outcome := do
  let callee ← decode code pc
  if hi ≤ lo then return .returned 0
  if hi ≤ size then return .tail callee 0 (base+lo) (hi-lo)
  none

theorem validSpan {code : Array Nat} {pc helper base lo hi size : Nat} (shape : decode code pc = some helper)
    (ordered : lo ≤ hi) (bounded : hi ≤ size) :
    exec code pc base lo hi size =
      some (if lo = hi then .returned 0 else .tail helper 0 (base+lo) (hi-lo)) := by
  by_cases h : lo = hi
  · simp [exec, shape, h]
  · have ne : ¬hi ≤ lo := by omega
    simp [exec, shape, ne, bounded, h]

end Norito.Native.ReleaseCrc
