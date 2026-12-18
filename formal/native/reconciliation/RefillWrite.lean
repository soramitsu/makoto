import RefillDraws
import RefillSlot

/-!
Receipt memory is distinct from the constant cache and tariff scratch.
The slot is passed to each group of stores in program order, with the
registers live at that group. The high hash store precedes the low one.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Refill
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option format.width 200

private def writePair (old : Slot) (off : Nat) (v : Generator.Pair) :=
  setBytes (setBytes old off 8 v.1) (off+8) 8 v.2

private def operand (s : Generator.State) (r : Nat) : Word := if r = 31 then 0 else s.x r

def Store.apply (s : Generator.State) (old : Slot) : Store → Slot
  | .hash q off => writePair old ((s.x 24).toNat + off - 416) (s.v q)
  | .tag r off => setBytes old (off-416) 2 (operand s r)
  | .word r off => setBytes old (off-416) 8 (operand s r)
  | .pair r t off => writePair old (off-416) (operand s r, operand s t)
  | .quad q off => writePair old (off-416) (s.v q)
  | .both q v off => writePair (writePair old (off-416) (s.v q)) (off+16-416) (s.v v)

def payWrite (s : Generator.State) (old : Slot) :=
  let a := markers.foldl (Store.apply (feeStart s)) old
  let b := tags.apply (marked s) a
  let c := account.apply (loaded s) b
  let d := payStores.foldl (Store.apply (chargedFee s)) c
  assessment.foldl (Store.apply (paidOut s)) d

def billWrite (t : Generator.State) (old : Slot) :=
  let a := emptyTags.apply (balanced t) old
  let b := monthStores.foldl (Store.apply (billed t)) a
  effective.foldl (Store.apply (finalMonth t)) b

-- Name the values once, before expanding the vectors into little-endian
-- writes. Inactive payloads never appear on the right-hand sides.
private def feeWords (old : Slot) (p : Word) (q : Generator.Pair)
    (rev n f : Word) (a b c : Generator.Pair) :=
  let t := writePair old (p.toNat+138-416) q
  let t := writePair t (p.toNat+122-416) q
  let t := setBytes t 120 2 0x101
  let t := writePair t 64 a
  let t := writePair t 80 (rev,f)
  let t := setBytes t 96 8 f
  let t := setBytes t 104 8 0
  let t := setBytes t 112 8 n
  let t := setBytes t 0 8 0
  writePair (writePair (writePair t 16 b) 32 c) 48 (n,f)

private theorem atFee (s : Generator.State) :
    (feeStart s).x 24 = s.x 24 ∧ (feeStart s).x 20 = s.x 20 ∧
    (feeStart s).stk = s.stk ∧ (feeStart s).v 0 = (0x0909090909090909,0x0909090909090909) := by
  simp (config := { decide := true }) only
    [feeStart,feeOps,picked,choose,Generator.exec,List.foldl,Generator.stepOp,
     Generator.State.set,Generator.put,if_true,if_false,and_self]

private theorem finishPay (t : Generator.State) (old : Slot) :
    let u := Generator.exec [mark] t
    let v := Generator.exec [keys] u
    let f := Generator.exec charge v
    let a := markers.foldl (Store.apply t) old
    let b := tags.apply u a
    let c := account.apply v b
    let d := payStores.foldl (Store.apply f) c
    assessment.foldl (Store.apply (revision.act f)) d =
      feeWords old (t.x 24) (t.v 0) (t.x 20) (t.x 9) (f.x 8) (t.pair 112) (t.pair 96) (t.pair 80) :=
  rfl

theorem paid {s : Generator.State} (h : Live s) (old : Slot) :
    payWrite s old = payment old (units s) (cost s) := by
  let t := feeStart s
  have registers : payWrite s old = feeWords old (t.x 24) (t.v 0) (t.x 20)
      (t.x 9) ((chargedFee s).x 8) (t.pair 112) (t.pair 96) (t.pair 80) := finishPay t old
  obtain ⟨cursor,rev,stk,hash⟩ := atFee s
  have same (off : Nat) : t.pair off = s.pair off := by
    unfold t Generator.State.pair
    rw [stk]
  rw [registers,same,same,same]
  unfold t
  rw [cursor,rev,hash,h.cursor,h.revision,number h,amount h,h.key,h.identity,h.period]
  rfl

private def monthWords (old : Slot) (k t : Generator.Pair) (rev v w : Word) :=
  let m := setBytes old 120 2 0
  let m := writePair m 64 k
  let m := writePair m 80 (rev,v)
  let m := setBytes m 96 8 w
  let m := setBytes m 104 8 (v-w)
  let m := setBytes m 112 8 0
  setBytes (writePair m 0 t) 16 8 0

private theorem month {t : Generator.State} (h : Live (finalMonth t)) (old : Slot) :
    billWrite t old = maintenance old (t.x 8) (t.x 9) := by
  have registers : billWrite t old = monthWords old ((finalMonth t).pair 112)
      ((finalMonth t).pair 32) ((finalMonth t).x 20) (t.x 8) (t.x 9) := by rfl
  rw [registers,h.key,h.time,h.revision]
  rfl

theorem charged {s : Generator.State} (h : Live s) (old : Slot) :
    billWrite (selected s) old = maintenance old (price s) (price s) := by
  have value := (tableRead h).1
  have copy (t : Generator.State) :
      (Generator.exec priceOps t).x 9 = (Generator.exec priceOps t).x 8 := by
    simp (config := { decide := true }) only
      [Generator.exec,priceOps,List.foldl,Generator.stepOp,Generator.State.set,
       Generator.put,if_true,if_false]
  have same : (selected s).x 9 = price s := (copy (based s)).trans value
  rw [month (kept h).2.1,value,same]

theorem discounted {s : Generator.State} (h : Live s) (old : Slot) :
    billWrite (reduced s) old = maintenance old (price s) (netFee s) := by
  have same (t : Generator.State) : (Generator.exec reduceOps t).x 8 = t.x 8 := rfl
  have value : (reduced s).x 8 = price s := (same (selected s)).trans (tableRead h).1
  rw [month (kept h).2.2,value,(partialFee h).2]

#print axioms paid
#print axioms charged
#print axioms discounted
end NiuePay.A64.Deferred.Capture.Projection.Refill
