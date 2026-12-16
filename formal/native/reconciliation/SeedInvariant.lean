import SeedProgram
import SeedArithmetic

/-!
Live registers at the common entry to every generation pass. The loop
carries the actual cursor, counter, RNG state and original allocation.
All other registers and the incoming scratch contents can vary.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Ready (s : State) (base p left : Word) : Prop where
  times3 : s.x 0 = 0xaaaaaaaaaaaaaaab
  max3 : s.x 1 = 0x5555555555555555
  count : s.x 2 = left
  length : s.x 8 = 1000000
  scale : s.x 9 = 0x2545f4914f6cdd1d
  cursor : s.x 10 = p+122
  times5 : s.x 11 = 0xcccccccccccccccd
  max5 : s.x 12 = 0x3333333333333333
  last : s.x 13 = 1000
  rates : s.x 14 = 1008
  max10 : s.x 15 = 0x1999999999999999
  time : s.x 16 = Retail.month+1
  revision : s.x 17 = 1
  original : s.x 22 = base
  low : s.v 0 = (100,200)
  upper : s.v 1 = (300,500)
  key : s.v 2 = (7,Retail.month)
  bytes : s.v 3 = (0x0909090909090909,0x0909090909090909)

private def patch (a imm : Word) (k : Nat) := (a &&& ~~~((65535 : Word) <<< k)) ||| (imm <<< k)

theorem prepared (p : Word) (s : State) :
    Ready (start p s) p p 1000000 ∧ (start p s).x 3 = Retail.seed := by
  have len : (patch 0x4240 15 16 &&& 0xffffffff) = 1000000 := by decide
  have a : patch 0xaaaaaaaaaaaaaaaa 0xaaab 0 = 0xaaaaaaaaaaaaaaab := by decide
  have b : patch 0xcccccccccccccccc 0xcccd 0 = 0xcccccccccccccccd := by decide
  have c : patch 0x9999999999999999 0x1999 48 = 0x1999999999999999 := by decide
  have roll : patch (patch (patch 0xdd1d 0x4f6c 16) 0xf491 32) 0x2545 48 =
      0x2545f4914f6cdd1d := by decide
  have tm : patch (patch 0x2781 0x96c4 16) 0x1a1 32 = Retail.month+1 := by decide
  have st : patch (patch (patch 0xcdef 0x89ab 16) 0x4567 32) 0x123 48 = Retail.seed := by decide
  have q0 : (literal 0x10004a6e0, literal (0x10004a6e0+8)) = (100,200) := by decide
  have q1 : (literal 0x10004a6f0, literal (0x10004a6f0+8)) = (300,500) := by decide
  have q2 : (literal 0x10004a6d0, literal (0x10004a6d0+8)) = (7,Retail.month) := by decide
  exact ⟨⟨a,rfl,len,len,roll,rfl,b,rfl,rfl,rfl,c,tm,rfl,rfl,q0,q1,q2,rfl⟩,st⟩

def firstPass (s : State) := exec pickOps s
def paid (s : State) := publish (exec payOps (firstPass s))
def assessed (s : State) := exec waiverOps (exec tariffOps (firstPass s))
def charged (s : State) := publish (exec monthOps (assessed s))
def discounted (s : State) := publish (exec monthOps (exec partialOps (assessed s)))

variable {s : State} {base p left : Word}

theorem kept (h : Ready s base p left) :
    Ready (paid s) base p left ∧ Ready (charged s) base p left ∧
    Ready (discounted s) base p left := by
  constructor
  · exact ⟨h.times3,h.max3,h.count,h.length,h.scale,h.cursor,h.times5,h.max5,h.last,
      h.rates,h.max10,h.time,h.revision,h.original,h.low,h.upper,h.key,h.bytes⟩
  constructor <;>
    exact ⟨h.times3,h.max3,h.count,h.length,h.scale,h.cursor,h.times5,h.max5,h.last,
      h.rates,h.max10,h.time,h.revision,h.original,h.low,h.upper,h.key,h.bytes⟩

-- STP post-index and SUBS at indices 87 and 88.
def advance (s : State) := (s.set 10 (s.x 10+160)).set 2 (s.x 2-1)

theorem advanced (h : Ready s base p left) :
    Ready (advance s) base (p+160) (left-1) ∧ (advance s).x 3 = s.x 3 := by
  refine ⟨⟨h.times3,h.max3,?_,h.length,h.scale,?_,h.times5,h.max5,h.last,h.rates,
    h.max10,h.time,h.revision,h.original,h.low,h.upper,h.key,h.bytes⟩,rfl⟩
  · change s.x 2 - 1 = _
    rw [h.count]
  · change s.x 10 + 160 = _
    rw [h.cursor, BitVec.add_assoc, BitVec.add_assoc]
    rfl

#print axioms prepared
#print axioms kept
#print axioms advanced
end NiuePay.A64.Deferred.Capture.Generator
