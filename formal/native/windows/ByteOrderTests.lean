/- Network byte order in the Windows x64 and A64 instruction models. -/
import X86
import Arm64

namespace Windows.ByteOrderTests

-- A numeric operand can carry arbitrary high bits. The result consists
-- of the four low bytes in reverse order, with no contribution above bit 31.
theorem reverse32_bytes (p : Image) (s : State) (x : Expr) (hi a b c d : Nat)
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256)
    (input : eval p s x = some (.num ((((hi * 256 + a) * 256 + b) * 256 + c) * 256 + d))) :
    eval p s x.reverse32 = some (.num (((d * 256 + c) * 256 + b) * 256 + a)) := by
  simp only [Expr.reverse32, eval, input, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Val.binary, arith, Option.some.injEq, Val.num.injEq, Nat.div_one]
  have drop (i j : Nat) (h : j < 256) : (i * 256 + j) / 256 = i := by omega
  have keep (i j : Nat) (h : j < 256) : (i * 256 + j) % 256 = j := by omega
  rw [show 16777216 = 65536 * 256 from rfl, show 65536 = 256 * 256 from rfl]
  simp only [← Nat.div_div_eq_div_mul, drop _ d hd, drop _ c hc, drop _ b hb,
    keep _ d hd, keep _ c hc, keep _ b hb, keep _ a ha]

-- Execute exactly one decoded instruction. Check its length, destination,
-- non-destructive source (when distinct) and preservation of the zero flag.
private def check (arm : Bool) (decoded : Option Insn) (size src dst : Nat)
    (input expected : Val) : Bool := (do
  let p : Image := ⟨arm, 0, 0, fun _ => none, [], [], {}⟩
  let s := initial p
  let regs := setReg s.regs 64 (.num 1)
  let regs := if src == p.sp then regs else setReg regs src input
  let insn ← decoded
  let t ← execute p { s with regs } insn
  guard (t.pc == .image size && getReg t.regs dst == expected)
  guard (src == dst || getReg t.regs src == getReg regs src)
  guard (getReg t.regs 64 == .num 1) : Option Unit).isSome

#guard check false (X86.decode 0 [0x0f, 0xc8]) 2 0 0 (.num 0x1234567801020304) (.num 0x04030201)
#guard check false (X86.decode 0 [0x41, 0x0f, 0xcc]) 3 12 12 (.num 0x80) (.num 0x80000000)
#guard check false (X86.decode 0 [0x0f, 0xcf]) 2 7 7 .unknown .unknown
#guard [[0x0f], [0x66, 0x0f, 0xc8], [0x48, 0x0f, 0xc8], [0x49, 0x0f, 0xcf],
        [0x0f, 0xcc]].all fun bytes => (X86.decode 0 bytes).isNone

#guard check true (Arm64.decode 0 0x5ac00800) 4 0 0 (.num 0x1234567801020304) (.num 0x04030201)
#guard check true (Arm64.decode 0 0x5ac00822) 4 1 2 (.knownLow 32 0x01020304) (.num 0x04030201)
#guard check true (Arm64.decode 0 0x5ac00be0) 4 31 0 .unknown (.num 0) -- WZR, not SP
#guard [0x5ac00400, 0xdac00800, 0xdac00c00, -- REV16, REV32 X, REV X
        0x5ac00812, 0x5ac00a40, 0x5ac0081f].all fun w => (Arm64.decode 0 w).isNone

end Windows.ByteOrderTests
