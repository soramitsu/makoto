import DeferredFrame
namespace NiuePay.A64.Deferred
open NiuePay.Batch NiuePay.Batch.DeltaLedger
set_option maxHeartbeats 2000000

def bit (a b : Word) : Word := (carry a b).pick 1 0

-- PC 226. ADDS sets two distinct carries for the scheduled high word.
def successWords (s d : Totals) (n : Word) : Totals :=
  ⟨s.p + d.m + n - d.p,
   d.wh + d.sh + d.ch + bit d.cl d.wl + bit (d.cl + d.wl) d.sl,
   d.cl + d.wl + d.sl,
   d.ch + s.ch + bit d.cl s.cl, d.cl + s.cl,
   d.wh + s.wh + bit d.wl s.wl, d.wl + s.wl,
   d.p, d.qh, d.ql, d.ph, d.pl⟩

-- PC 322. The refused row leaves the negative count and all deltas intact.
def refusedWords (s d : Totals) (neg : Word) : Totals :=
  ⟨-(d.p + neg),
   d.ch + d.sh + d.wh + bit d.wl d.cl + bit (d.wl + d.cl) d.sl,
   d.wl + d.cl + d.sl,
   d.ch + s.ch + bit d.cl s.cl, d.cl + s.cl,
   d.wh + s.wh + bit d.wl s.wl, d.wl + s.wl,
   d.p, d.qh, d.ql, d.ph, d.pl⟩

theorem bitEq (a b : Word) :
    bit a b = (if a.toNat + b.toNat < 2^64 then 0 else 1) := by
  by_cases ok : a.toNat + b.toNat < 2^64 <;> simp [bit, carry, test, Test.pick, ok]

theorem incEq (h a b : Word) : h + bit a b = upper h b a := by
  rw [bitEq, upper, Nat.add_comm a.toNat]
  split <;> simp

private theorem roomEq (h a b : Word) : roomUpper h a b = h + bit a b := by
  rw [roomUpper_eq, bitEq, upper]
  split <;> simp

private theorem bitFlip (a b : Word) : bit a b = bit b a := by
  rw [bitEq, bitEq, Nat.add_comm]

private theorem countEq (p m n q : Word) :
    p + m + n - q = m + (n - (q - p)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

private theorem negativeEq (p m n q : Word) :
    -(q + (-(p + m) - n)) = m + (n - (q - p)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

theorem decrement (p m i : Word) : -(p + m) - i - 1 = -(p + m) - (i + 1) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]

theorem successEq (s d : Totals) (n : Word) : successWords s d n = publish s d n := by
  simp only [successWords, publish, merge, collected, waived, scheduled, credit, roomEq,
    countEq, bitFlip d.cl s.cl, bitFlip d.wl s.wl, bitFlip (d.cl + d.wl) d.sl]
  congr 1 <;> ac_rfl

theorem refusedEq (s d : Totals) (i : Word) :
    refusedWords s d (-(s.p + d.m) - i) = publish s d i := by
  simp only [refusedWords, publish, merge, collected, waived, scheduled, credit, roomEq,
    negativeEq, BitVec.add_comm d.wl d.cl, bitFlip d.wl d.cl,
    bitFlip d.cl s.cl, bitFlip d.wl s.wl, bitFlip (d.cl + d.wl) d.sl]
  congr 1 <;> ac_rfl

#print axioms bitEq
#print axioms incEq
#print axioms decrement
#print axioms successEq
#print axioms refusedEq
end NiuePay.A64.Deferred
