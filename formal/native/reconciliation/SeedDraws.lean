import SeedInvariant

/-!
Recover the actual unsigned decisions and amount calculations. Draws
are named by position and use the original unmultiplied RNG state.
The optional fourth draw is observable in the next iteration.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def a (s : State) := Retail.next (s.x 3)
def b (s : State) := Retail.next (a s).2
def c (s : State) := Retail.next (b s).2
def d (s : State) := Retail.next (c s).2

def mult (v : Word × Word) (s : State) := v.2 * s.x 9

def quantity (s : State) :=
  let v := mult (b s) s
  let q := high v (s.x 0) >>> 1
  v - (q + (q <<< 1)) + 1

def amount (s : State) :=
  if decide (mult (c s) s * s.x 0 ≤ s.x 1) then (0 : Word)
  else (quantity s + (quantity s <<< 2)) <<< 1

def index (s : State) :=
  let v := mult (b s) s
  let q := high v (s.x 11) >>> 2
  v - (q + (q <<< 2))

def price (s : State) := (assessed s).x 6

def rate (draw : Word) : Word :=
  match (draw % 5).toNat with
  | 0 => 100
  | 1 => 200
  | 2 => 300
  | 3 => 500
  | _ => 1000

def net (s : State) :=
  let v := mult (d s) s
  v - (v / price s)*price s

variable {s : State} {base p left : Word}

theorem selectKind (h : Ready s base p left) :
    (firstPass s).ls = decide ((a s).1 % 5 = 0) := by
  change decide ((a s).2 * s.x 9 * s.x 11 ≤ s.x 12) = _
  rw [h.scale, h.times5, h.max5]
  change decide ((a s).1 * 0xcccccccccccccccd ≤ 0x3333333333333333) = _
  simp only [div5]

theorem quantityEq (h : Ready s base p left) :
    quantity s = 1 + (b s).1 % 3 := by
  unfold quantity mult
  rw [h.scale, h.times3]
  exact (congrArg (fun t : Word => t+1) (rem3 (b s).1)).trans (BitVec.add_comm _ _)

theorem amountEq (h : Ready s base p left) :
    amount s = if (c s).1 % 3 = 0 then 0 else (1 + (b s).1 % 3) * 10 := by
  unfold amount mult
  rw [h.scale, h.times3, h.max3, quantityEq h]
  change (if decide ((c s).1 * 0xaaaaaaaaaaaaaaab ≤ 0x5555555555555555) then _ else _) = _
  simp only [decide_eq_true_eq, div3]
  split
  · rfl
  · rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
        BitVec.add_comm, ← BitVec.mul_succ, BitVec.mul_assoc]
    rfl

theorem indexEq (h : Ready s base p left) : index s = (b s).1 % 5 := by
  unfold index mult
  rw [h.scale, h.times5]
  exact rem5 _

theorem priceEq (h : Ready s base p left) : price s = rate (b s).1 := by
  change put (s.stp 1008 (s.v 0) (s.v 1)).stk 1040 (s.x 13)
    ((s.x 14).toNat + 8*(index s).toNat) = _
  rw [h.low, h.upper, h.last, h.rates, indexEq h, rate]
  have bound : ((b s).1 % 5).toNat < 5 := BitVec.lt_def.mp
    (BitVec.umod_lt _ (by decide : (0 : Word) < 5))
  generalize ((b s).1 % 5).toNat = k at *
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem priceLive (h : Ready s base p left) : price s ≠ 0 := by
  rw [priceEq h, rate]
  split <;> decide

theorem waiver (h : Ready s base p left) :
    (assessed s).ls = decide ((c s).1 % 10 = 0) := by
  change decide (((c s).2 * s.x 9 * s.x 11).rotateRight 1 ≤ s.x 15) = _
  rw [h.scale, h.times5, h.max10]
  change decide (((c s).1 * 0xcccccccccccccccd).rotateRight 1 ≤ 0x1999999999999999) = _
  simp only [div10]

theorem netEq (h : Ready s base p left) : net s = (d s).1 % rate (b s).1 := by
  unfold net mult
  rw [h.scale, priceEq h]
  exact remVar _ _

#print axioms selectKind
#print axioms quantityEq
#print axioms amountEq
#print axioms indexEq
#print axioms priceEq
#print axioms priceLive
#print axioms waiver
#print axioms netEq
end NiuePay.A64.Deferred.Capture.Generator
