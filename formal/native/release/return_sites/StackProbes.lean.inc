import Lean
def bits (w low n : Nat) := (w >>> low) % (2^n)
def probe (z k high low : Nat) : Option (Nat × Nat) := do
  -- MOVZ W9,#imm16 and MOVK W9,#imm16,LSL #16 set all of X9.
  guard (z &&& 0xffe0001f == 0x52800009 && k &&& 0xffe0001f == 0x72a00009)
  -- The two SUB SP,SP instructions execute after the returning Darwin probe.
  guard (high &&& 0xffc003ff == 0xd14003ff && low &&& 0xffc003ff == 0xd10003ff)
  return (bits z 5 16 + 65536*bits k 5 16, 4096*bits high 10 12 + bits low 10 12)
