import RefillWrite
import RefillImage

/-!
The state and slot at word 185, before X0 and X1 setup for push_row. A branch to the zero
divisor trap is represented by none, as is an unexpected successor.
The reused slot may contain any physical bytes on entry.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Refill
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option format.width 200

def finishBill (s : Generator.State) (old : Slot) :=
  (finalMonth s,billWrite s old)

def step (s : Generator.State) (old : Slot) : Option (Generator.State × Slot) :=
  let pc := Code.kind 108 (picked s)
  if pc = 109 then
    if Code.jump.next 142 (paidOut s) = 185 then some (paidOut s,payWrite s old)
    else none
  else if pc = Code.billTarget then
    let t := selected s
    if full.next 166 t = 174 then some (finishBill t old)
    else if nonzero.next 167 t = 168 then some (finishBill (reduced s) old)
    else none
  else none

def specification (s : Generator.State) : Receipt × Word :=
  if (first s).1 % 5 = 0 then
    if (third s).1 % 10 = 0 then (Generator.monthRow (price s) (netFee s),(fourth s).2)
    else (Generator.monthRow (price s) (price s),(third s).2)
  else (Generator.feeRow (units s) (cost s),(third s).2)

theorem source (s : Generator.State) : specification s = Retail.receipt (s.x 21) := by rfl

variable {s : Generator.State}
attribute [local irreducible] picked selected reduced paidOut finalMonth payWrite billWrite
  first second third fourth units cost price netFee Generator.feeRow Generator.monthRow

theorem paths (h : Live s) (old : Slot) :
    step s old = if (first s).1 % 5 = 0 then
      if (third s).1 % 10 = 0 then some (finishBill (reduced s) old)
      else some (finishBill (selected s) old)
    else some (paidOut s,payWrite s old) := by
  have nz : (selected s).x 8 ≠ 0 := by
    rw [(tableRead h).1]
    exact (tableRead h).2.2
  simp only [step,Code.kind,Code.billTarget,Code.jump,Generator.Branch.next,full,nonzero,
    kind h,(partialFee h).1,if_neg nz,decide_eq_true_eq]
  split <;> simp

theorem iteration (h : Live s) (old : Slot) :
    ∃ t slot, step s old = some (t,slot) ∧ Live t ∧
      t.x 21 = (Retail.receipt (s.x 21)).2 ∧ Encodes slot (Retail.receipt (s.x 21)).1 ∧
      ∀ i, 154 ≤ i → slot i = old i := by
  rw [← source,paths h]
  obtain ⟨pa,ch,ds⟩ := kept h
  obtain ⟨seedP,seedC,seedD⟩ := nextSeed s
  by_cases m : (first s).1 % 5 = 0
  · by_cases d : (third s).1 % 10 = 0
    · simp only [specification,if_pos m,if_pos d,finishBill,discounted h]
      exact ⟨_,_,rfl,ds,seedD,billBytes _ _ _,maintenanceTail _ _ _⟩
    · simp only [specification,if_pos m,if_neg d,finishBill,charged h]
      exact ⟨_,_,rfl,ch,seedC,billBytes _ _ _,maintenanceTail _ _ _⟩
  · simp only [specification,if_neg m,paid h]
    exact ⟨_,_,rfl,pa,seedP,paymentBytes _ _ _,paymentTail _ _ _⟩

#print axioms source
#print axioms paths
#print axioms iteration
end NiuePay.A64.Deferred.Capture.Projection.Refill
