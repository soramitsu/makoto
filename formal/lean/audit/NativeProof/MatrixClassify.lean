import audit.NativeProof.MatrixRead

namespace NativeProof.MatrixClassify
open CoreExec
open Comparison (Scratch)
open ProductLoop (writes)
open MatrixWire (Input)
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- Rebind the four already-read words while preserving the row and column
loop inputs and both sign accumulators. -/
def wordsState (w sg l h : Nat) (s : Scratch) := writes s
  [(26,.word w),(32,.word sg),(35,.word l),(38,.word h)]
def frame (m : Input) (r c : Nat) (pos neg : List Nat) (a b : Nat) (wide : Bool)
    (w sg l h : Nat) (s : Scratch) :=
  MatrixRead.frame m r c pos neg a b wide (wordsState w sg l h s)

def hiZero (h : Nat) := Val.word h == Val.word 0
def lowEnough (l : Nat) := decide (l ≤ 0xffffffff)
def weightEnough (w : Nat) := decide (w ≤ 0xffff)
def eligible (l h w : Nat) := hiZero h && lowEnough l && weightEnough w

theorem rebind {m : Input} (z : MatrixWire.Cursor m) (pos neg : List Nat) (a b : Nat)
    (wide : Bool) (s : Scratch) (bad : Bool) :
    let r := MatrixRead.row z
    let c := MatrixRead.col z
    let st := MatrixRead.fieldsState m r c (MatrixRead.weightState m r s true) bad
    MatrixRead.frame m r c pos neg a b wide st =
    frame m r c pos neg a b wide (MatrixWire.weight m r) (MatrixWire.field m r c 0)
      (MatrixWire.field m r c 1) (MatrixWire.field m r c 2) st := by cbv

def sHigh (s : Scratch) (bit : Bool) := writes s [(40,.flag bit)]
def sLow (s : Scratch) (hz small : Bool) :=
  if hz then writes s [(42,.flag small),(41,.flag small)] else writes s [(41,.flag false)]
def setShort (s : Scratch) (bit : Bool) := writes s [(43,.flag bit)]
def sWeight (s : Scratch) (low weight : Bool) :=
  setShort (if low then writes s [(44,.flag weight)] else s) (low && weight)

section
attribute [local cbv_opaque] lowEnough weightEnough
@[local cbv_eval] private theorem lowOp (l : Nat) :
    binary .le (.word l) (.word 0xffffffff) = some (.flag (lowEnough l)) := rfl
@[local cbv_eval] private theorem weightOp (w : Nat) :
    binary .le (.word w) (.word 0xffff) = some (.flag (weightEnough w)) := rfl

private theorem highStage (p : Nat → Option Fn) (m : Input) (r c : Nat) (pos neg : List Nat) (a b : Nat)
    (wide : Bool) (w sg l h fuel : Nat) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+1) (frame m r c pos neg a b wide w sg l h s) (Matrix.testHigh ++ tail) =
    Matrix.result p fuel (frame m r c pos neg a b wide w sg l h (sHigh s (hiZero h))) tail := by cbv

private theorem lowStage (p : Nat → Option Fn) (m : Input) (r c : Nat) (pos neg : List Nat) (a b : Nat)
    (wide : Bool) (w sg l h fuel : Nat) (s : Scratch) (tail : List Stmt) (hz : Bool) :
    let start := sHigh s hz
    Matrix.result p (fuel+3) (frame m r c pos neg a b wide w sg l h start) (Matrix.testLow ++ tail) =
    Matrix.result p (if hz then fuel else fuel+1)
      (frame m r c pos neg a b wide w sg l h (sLow start hz (lowEnough l))) tail := by cases hz <;> cbv

private theorem weightStage (p : Nat → Option Fn) (m : Input) (r c : Nat) (pos neg : List Nat) (a b : Nat)
    (wide : Bool) (w sg l h fuel : Nat) (s : Scratch) (tail : List Stmt) (hz sl : Bool) :
    let start := sLow s hz sl
    Matrix.result p (fuel+3) (frame m r c pos neg a b wide w sg l h start) (Matrix.testWeight ++ tail) =
    Matrix.result p (if hz && sl then fuel else fuel+1)
      (frame m r c pos neg a b wide w sg l h (sWeight start (hz && sl) (weightEnough w))) tail := by
  cases hz <;> cases sl <;> cbv
end

/-- The emitted short/wide classifier writes exactly the conjunction of
the three source thresholds, for arbitrary raw machine words. -/
theorem classify (p : Nat → Option Fn) (m : Input) (r c : Nat) (pos neg : List Nat) (a b : Nat)
    (wide : Bool) (w sg l h fuel : Nat) (s : Scratch) (tail : List Stmt) :
    ∃ spent st, spent ≤ 7 ∧
      Matrix.result p (fuel+7) (frame m r c pos neg a b wide w sg l h s) (Matrix.classify ++ tail) =
      Matrix.result p (fuel+7-spent) (frame m r c pos neg a b wide w sg l h (setShort st (eligible l h w))) tail := by
  rw [show Matrix.classify ++ tail =
    Matrix.testHigh ++ (Matrix.testLow ++ (Matrix.testWeight ++ tail)) by rfl, highStage p _ _ _ _ _ _ _ _ _ _ _ _ (fuel+6), lowStage p _ _ _ _ _ _ _ _ _ _ _ _ (fuel+3)]
  cases hz : hiZero h <;> cases sl : lowEnough l <;> cases sw : weightEnough w <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals first | rw [weightStage p _ _ _ _ _ _ _ _ _ _ _ _ (fuel+1)] | rw [weightStage p _ _ _ _ _ _ _ _ _ _ _ _ fuel]
  all_goals simp only [sw, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  all_goals
    refine ⟨(if hiZero h then (if lowEnough l then 7 else 6) else 5),
      (if hiZero h && lowEnough l then writes (sLow (sHigh s (hiZero h)) (hiZero h) (lowEnough l)) [(44,.flag (weightEnough w))]
       else sLow (sHigh s (hiZero h)) (hiZero h) (lowEnough l)), ?_, ?_⟩
  all_goals simp [hz, sl, sw, eligible, sWeight, setShort]

theorem eligible_iff (l h w : Nat) :
    eligible l h w = true ↔ h=0 ∧ l≤0xffffffff ∧ w≤0xffff := by
  simp [eligible,hiZero,lowEnough,weightEnough,Bool.and_eq_true, and_assoc]

end NativeProof.MatrixClassify
