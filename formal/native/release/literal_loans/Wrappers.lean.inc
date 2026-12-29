import Lean
def bits (w index count : Nat) := (w >>> index) % (2^count)
def imm12 (w : Nat) := bits w 10 12
def imm9 (w : Nat) : Int := let v := bits w 12 9; if v<256 then (v:Int) else (v:Int)-512
def privateFrame := imm12 @0@
def fp : Int := -(privateFrame : Int) + imm12 @1@
def zeroBegin : Int := fp + imm9 @2@
def pairA : Int := fp - imm12 @3@
def pairB : Int := fp - imm12 @4@
theorem freshPairs (top : Int) (valid : 32 ≤ top ∧ top < 2^64 ∧ top % 16 = 0) :
    top-privateFrame ≤ top+pairB ∧ top+pairB+2 = top+pairA ∧ top+pairA+2 ≤ top ∧
    pairB = zeroBegin ∧ pairA+2 = zeroBegin+4 ∧ 0 ≤ top+pairB ∧ top+pairA+2 < 2^64 := by
  simp [privateFrame, fp, imm9, imm12, bits, pairA, pairB, zeroBegin]; omega
theorem prefixDomain (desc : Nat → BitVec 64) :
    desc (8*bits @5@ 10 12) ≤ desc 8 := by change desc 8 ≤ desc 8; exact BitVec.le_refl _
