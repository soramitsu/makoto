import Arm64
import X86
namespace Windows

def bytes (n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => n % 256 :: bytes (n >>> 8) k

def fetch (arm : Bool) (base length text pc : Nat) : Option Insn := do
  guard (base ≤ pc ∧ pc < base + length)
  let offset := pc - base
  let tail := text >>> (offset * 8)
  let remaining := length - offset
  if arm then
    guard (4 ≤ remaining ∧ pc % 4 = 0)
    Arm64.decode pc (tail % 2^32)
  else X86.decode pc (bytes tail (min 15 remaining))

end Windows
