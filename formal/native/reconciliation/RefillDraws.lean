import RefillReady

/-!
Arithmetic at the cuts in bounded::<true>. In particular, the second
draw begins before the LS branch, and X21 advances again only on the
partial charge path. A fourth draw with a zero divisor is unreachable.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Refill
open NiuePay.Batch Generator
set_option maxRecDepth 16384
set_option maxHeartbeats 240000
set_option format.width 200

def first (s : Generator.State) := Retail.next (s.x 21)
def second (s : Generator.State) := Retail.next (first s).2
def third (s : Generator.State) := Retail.next (second s).2
def fourth (s : Generator.State) := Retail.next (third s).2

def units (s : Generator.State) := 1 + (second s).1 % 3
def cost (s : Generator.State) : Word := if (third s).1 % 3 = 0 then 0 else units s * 10
def price (s : Generator.State) := Generator.rate (second s).1
def netFee (s : Generator.State) := (fourth s).1 % price s

variable {s : Generator.State}

theorem kind (h : Live s) :
    (picked s).ls = decide ((first s).1 % 5 = 0) := by
  change decide ((first s).2 * s.x 22 * s.x 26 ≤ s.x 27) = _
  rw [h.scale,h.times5,h.max5]
  change decide ((first s).1 * 0xcccccccccccccccd ≤ 0x3333333333333333) = _
  simp only [div5]

-- Normalize register updates once at each cut. This keeps the kernel
-- from repeatedly unfolding all earlier steps of the generator.
private theorem paymentStep (s : Generator.State) :
    let v := (second s).2 * s.x 22
    let q := high v (s.x 19) >>> 1
    let f := feeStart s
    f.x 9 = v - (q + (q <<< 1)) + BitVec.ofNat 64 1 ∧ f.x 21 = (third s).2 ∧
    f.x 8 = (third s).2 * s.x 22 ∧ f.x 10 = (f.x 9 + (f.x 9 <<< 2)) <<< 1 ∧
    f.x 19 = s.x 19 := by
  simp (config := { decide := true }) only
    [feeStart,feeOps,picked,choose,exec,List.foldl,stepOp,State.set,State.addr,Generator.put,
     if_true,if_false,first,second,third,Retail.next,BitVec.ofNat_add,BitVec.ofNat_toNat,
     BitVec.setWidth_eq,and_self]

theorem number (h : Live s) : (feeStart s).x 9 = units s := by
  rw [(paymentStep s).1,h.scale,h.times3]
  exact (congrArg (fun t : Word => t+1) (rem3 (second s).1)).trans (BitVec.add_comm _ _)

theorem amount (h : Live s) : (chargedFee s).x 8 = cost s := by
  obtain ⟨_,_,value,double,times⟩ := paymentStep s
  have decision (t : Generator.State) :
      (Generator.exec charge (Generator.exec [keys] (Generator.exec [mark] t))).x 8 =
        (if decide (t.x 8 * t.x 19 ≤ Mask.fives.value) then 0 else t.x 10) := rfl
  refine (decision (feeStart s)).trans ?_
  rw [value,double,times,h.scale,h.times3,number h,cost]
  change (if decide ((third s).1 * 0xaaaaaaaaaaaaaaab ≤ 0x5555555555555555) then _ else _) = _
  simp only [decide_eq_true_eq,div3]
  split
  · rfl
  · rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow,
        BitVec.add_comm,← BitVec.mul_succ,BitVec.mul_assoc]
    rfl

-- The tariff block finishes the second draw and keeps it in X9 for the next one.
private theorem tariffStep (s : Generator.State) :
    let v := (second s).2 * s.x 22
    let q := high v (s.x 26) >>> 2
    (based s).x 10 = s.x 29 - 144 ∧ (based s).x 8 = v - (q + (q <<< 2)) ∧
    (based s).x 9 = (second s).2 ∧ (based s).x 22 = s.x 22 ∧ (based s).x 26 = s.x 26 ∧
    (based s).stk = (schedule s).stk := by
  simp (config := { decide := true }) only
    [based,locate,Calc.act,exec,tariff,List.foldl,stepOp,State.set,Generator.put,
     if_true,if_false,and_true]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem tariffIndex (h : Live s) :
    (based s).x 10 = 608 ∧ (based s).x 8 = (second s).1 % 5 ∧
    (based s).stk = (schedule s).stk := by
  obtain ⟨base,index,_,_,_,stk⟩ := tariffStep s
  refine ⟨?_,?_,stk⟩
  · rw [base,h.frame]
    decide
  · rw [index,h.scale,h.times5]
    exact rem5 _

private theorem priceStep (t : Generator.State) :
    let u := Generator.exec priceOps t
    u.x 8 = t.stk ((t.x 10).toNat + 8*(t.x 8).toNat) ∧
    u.x 21 = (Retail.next (t.x 9)).2 ∧ u.x 22 = t.x 22 ∧
    u.ls = decide (((u.x 21 * t.x 22 * t.x 26).rotateRight 1) ≤ 0x1999999999999999) := by
  have mask : ((Mask.nines.value &&& ~~~((65535 : Word) <<< 48)) ||| (BitVec.ofNat 64 0x1999 <<< 48)) =
      0x1999999999999999 := by decide
  simp (config := { decide := true }) only
    [exec,priceOps,List.foldl,stepOp,State.set,Generator.put,if_true,if_false,
     Retail.next,mask,and_self]

private theorem selectedSeed (s : Generator.State) : (selected s).x 21 = (third s).2 := by
  rw [selected,(priceStep (based s)).2.1,(tariffStep s).2.2.1]
  rfl

theorem tableRead (h : Live s) :
    (selected s).x 8 = price s ∧ 608 + 8*((based s).x 8).toNat + 8 ≤ 648 ∧ price s ≠ 0 := by
  have bound : ((second s).1 % 5).toNat < 5 :=
    BitVec.lt_def.mp (BitVec.umod_lt _ (by decide : (0 : Word) < 5))
  obtain ⟨base,index,stk⟩ := tariffIndex h
  obtain ⟨_,r0,r1,r2,r3,r4⟩ := scheduled h
  refine ⟨?_,by rw [index]; omega,?_⟩
  · rw [selected,(priceStep (based s)).1,base,index,stk,price,Generator.rate]
    generalize ((second s).1 % 5).toNat = k at *
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
  · unfold price Generator.rate
    split <;> decide

private theorem reduceStep (t : Generator.State) :
    let u := Generator.exec reduceOps t
    let v := (Retail.next (t.x 21)).2 * t.x 22
    u.x 9 = v - (v / t.x 8) * t.x 8 ∧ u.x 21 = (Retail.next (t.x 21)).2 := by
  simp (config := { decide := true }) only
    [exec,reduceOps,List.foldl,stepOp,State.set,Generator.put,if_true,if_false,
     Retail.next,and_self]

theorem partialFee (h : Live s) :
    (selected s).ls = decide ((third s).1 % 10 = 0) ∧
    (reduced s).x 9 = netFee s := by
  obtain ⟨_,_,_,scale,times,_⟩ := tariffStep s
  obtain ⟨_,_,mul,condition⟩ := priceStep (based s)
  change (selected s).x 22 = (based s).x 22 at mul
  change (selected s).ls = decide ((((selected s).x 21 * (based s).x 22 *
    (based s).x 26).rotateRight 1) ≤ 0x1999999999999999) at condition
  constructor
  · rw [condition,selectedSeed,scale,times,h.scale,h.times5]
    change decide (((third s).1 * 0xcccccccccccccccd).rotateRight 1 ≤ 0x1999999999999999) = _
    simp only [div10]
  · rw [reduced,(reduceStep (selected s)).1,selectedSeed,mul,scale,h.scale,(tableRead h).1]
    exact remVar _ _

private theorem monthSeed (t : Generator.State) : (finalMonth t).x 21 = t.x 21 := rfl

theorem nextSeed (s : Generator.State) :
    (paidOut s).x 21 = (third s).2 ∧
    (finalMonth (selected s)).x 21 = (third s).2 ∧
    (finalMonth (reduced s)).x 21 = (fourth s).2 := by
  have seed (t : Generator.State) :
      (revision.act (Generator.exec charge (Generator.exec [keys] (Generator.exec [mark] t)))).x 21 =
        t.x 21 := rfl
  refine ⟨(seed (feeStart s)).trans (paymentStep s).2.1,(monthSeed _).trans (selectedSeed s),?_⟩
  rw [monthSeed,reduced,(reduceStep (selected s)).2,selectedSeed]
  rfl

#print axioms kind
#print axioms number
#print axioms amount
#print axioms tariffIndex
#print axioms tableRead
#print axioms partialFee
#print axioms nextSeed
end NiuePay.A64.Deferred.Capture.Projection.Refill
