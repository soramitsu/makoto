import RefillMachine

/-!
Live setup constants for the bounded receipt generator. The six
cached vectors occupy SP+32 through SP+127. Materializing a tariff
table at FP-144 preserves this cache on both maintenance paths.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Refill
open NiuePay.Batch Generator
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option format.width 200

structure Live (s : Generator.State) : Prop where
  times3 : s.x 19 = 0xaaaaaaaaaaaaaaab
  revision : s.x 20 = 1
  scale : s.x 22 = 0x2545f4914f6cdd1d
  cursor : s.x 24 = 416
  times5 : s.x 26 = 0xcccccccccccccccd
  max5 : s.x 27 = 0x3333333333333333
  frame : s.x 29 = 752
  time : s.pair 32 = (1, Retail.month+1)
  upper : s.pair 48 = (300,500)
  low : s.pair 64 = (100,200)
  period : s.pair 80 = (Retail.month,1)
  identity : s.pair 96 = (1,7)
  key : s.pair 112 = (7,Retail.month)

private def patch (v imm : Word) (shift : Nat) :=
  (v &&& ~~~((65535 : Word) <<< shift)) ||| (imm <<< shift)

private def vector (p : Nat) : Generator.Pair := (literal p, literal (p+8))

theorem prepared (s : Generator.State) (seed : Word) :
    Live (begin s seed) ∧ (begin s seed).x 21 = seed := by
  have three : patch 0xaaaaaaaaaaaaaaaa 0xaaab 0 = 0xaaaaaaaaaaaaaaab := by decide
  have five : patch 0xcccccccccccccccc 0xcccd 0 = 0xcccccccccccccccd := by decide
  have scale : patch (patch (patch 0xdd1d 0x4f6c 16) 0xf491 32) 0x2545 48 =
      0x2545f4914f6cdd1d := by decide
  have time : vector 0x10003ea70 = (1,Retail.month+1) := by decide
  have upper : vector 0x10003ea60 = (300,500) := by decide
  have low : vector 0x10003ea50 = (100,200) := by decide
  have period : vector 0x10003ea40 = (Retail.month,1) := by decide
  have identity : vector 0x10003ea30 = (1,7) := by decide
  have key : vector 0x10003ea20 = (7,Retail.month) := by decide
  exact ⟨⟨three,rfl,scale,rfl,five,rfl,rfl,time,upper,low,period,identity,key⟩,rfl⟩

variable {s : Generator.State}

theorem scheduled (h : Live s) :
    Live (schedule s) ∧ (schedule s).stk 608 = 100 ∧ (schedule s).stk 616 = 200 ∧
    (schedule s).stk 624 = 300 ∧ (schedule s).stk 632 = 500 ∧ (schedule s).stk 640 = 1000 := by
  have writes : (schedule s).stk = Generator.put (s.stp 608 (100,200) (300,500)).stk 640 1000 := by
    change Generator.put (s.stp ((s.x 29).toNat-144) (s.pair 64) (s.pair 48)).stk
      ((s.x 29).toNat-112) 1000 = _
    rw [h.frame,h.low,h.upper]
    rfl
  refine ⟨⟨h.times3,h.revision,h.scale,h.cursor,h.times5,h.max5,h.frame,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,?_⟩
  · rw [Generator.State.pair,writes]; exact h.time
  · rw [Generator.State.pair,writes]; exact h.upper
  · rw [Generator.State.pair,writes]; exact h.low
  · rw [Generator.State.pair,writes]; exact h.period
  · rw [Generator.State.pair,writes]; exact h.identity
  · rw [Generator.State.pair,writes]; exact h.key
  all_goals rw [writes]; rfl

-- Outside the explicitly checked tariff writes, the arithmetic paths
-- update only temporaries, the evolving RNG state, vectors and flags.
private def temporary (d : Nat) : Bool :=
  d == 8 || d == 9 || d == 10 || d == 11 || d == 21

private def permitted : Generator.Op → Bool
  | .mov d .. | .zero _ d .. | .keep _ d .. | .mask d .. | .addI d ..
  | .indexed d .. | .eor _ d .. | .mul d .. | .umulh d .. | .shift _ d ..
  | .add d .. | .sub d .. | .selectZero d .. | .ror d .. | .udiv d ..
  | .msub d .. => temporary d
  | .cmp .. | .splat9 .. | .restorePair .. => true
  | _ => false

private theorem update (h : Live s) {d : Nat} {w : Word} (ok : temporary d = true) :
    Live (s.set d w) := by
  simp only [temporary,Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with (((rfl|rfl)|rfl)|rfl)|rfl <;>
    exact ⟨h.times3,h.revision,h.scale,h.cursor,h.times5,h.max5,h.frame,
      h.time,h.upper,h.low,h.period,h.identity,h.key⟩

private theorem instruction (h : Live s) (op : Generator.Op) (ok : permitted op = true) :
    Live (Generator.stepOp (fun _ => 0) s op) := by
  cases op <;> simp only [permitted,Generator.stepOp] at ok ⊢
  all_goals first
    | contradiction
    | exact update h ok
    | exact ⟨h.times3,h.revision,h.scale,h.cursor,h.times5,h.max5,h.frame,
        h.time,h.upper,h.low,h.period,h.identity,h.key⟩

private theorem block (h : Live s) (ops : List Generator.Op) (ok : ops.all permitted = true) :
    Live (Generator.exec ops s) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    exact ih (instruction h op ok.1) ok.2

private theorem reload (h : Live s) (v off : Nat) : Live ((Calc.reload v off).act s) :=
  ⟨h.times3,h.revision,h.scale,h.cursor,h.times5,h.max5,h.frame,
    h.time,h.upper,h.low,h.period,h.identity,h.key⟩

private theorem month (h : Live s) : Live (finalMonth s) :=
  reload (reload (block h [waive] (by decide)) 0 112) 0 32

theorem kept (h : Live s) :
    Live (paidOut s) ∧ Live (finalMonth (selected s)) ∧ Live (finalMonth (reduced s)) := by
  have a := block h choose (by decide)
  have b := block (block a feeOps (by decide)) [mark] (by decide)
  have c := block (block b [keys] (by decide)) charge (by decide)
  have d := block (scheduled h).1 tariff (by decide)
  have e : Live (based s) := update d (d := 10) (w := (schedule s).x 29 - 144) (by decide)
  have f : Live (selected s) := block e priceOps (by decide)
  exact ⟨reload c 0 80,month f,month (block f reduceOps (by decide))⟩

#print axioms prepared
#print axioms scheduled
#print axioms kept
end NiuePay.A64.Deferred.Capture.Projection.Refill
