import audit.NativeProof.MatrixWire

namespace NativeProof.MatrixRead
open CoreExec
open Comparison (Scratch)
open ProductLoop (writes)
open MatrixWire
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

def row {m : Input} (z : Cursor m) := z.row
def col {m : Input} (z : Cursor m) := z.column

def inputs (m : Input) (r : Nat) (s : Scratch) : Scratch :=
  writes s [(0,.words (cells m)),(1,.words (multipliers m)),(2,.word (columns m)),(3,.word (rows m)),(23,.word r)]

def frame (m : Input) (r c : Nat) (pos neg : List Nat) (a b : Nat) (wide : Bool) (s : Scratch) :=
  Matrix.frame c pos neg a b wide (inputs m r s)

def weightState (m : Input) (r : Nat) (s : Scratch) (bit : Bool) := writes s
  [(24,.flag true),(25,.word r),(26,.word (weight m r)),(27,.flag bit)]

def fieldsState (m : Input) (r c : Nat) (s : Scratch) (bad : Bool) := writes s
  [(28,.word (rowStart m r)),(29,.word (cellNumber m r c)),(30,.word (address m r c)),
   (31,.word (address m r c)),(32,.word (field m r c 0)),(33,.word (address m r c+1)),
   (34,.word (address m r c+1)),(35,.word (field m r c 1)),(36,.word (address m r c+2)),
   (37,.word (address m r c+2)),(38,.word (field m r c 2)),(39,.flag bad)]

def badSign (v : Nat) := decide (v > 1)

private theorem checkedMul (a b : Nat) (fit : a*b < 2^64) :
    binary .mul (.word a) (.word b) = some (.word (a*b)) := by
  change ((do guard (a*b < 2^64); return Val.word (a*b)) : Option Val) = _
  simp [guard,fit]

section
attribute [local cbv_opaque] row col cells multipliers rows columns rowStart cellNumber address weight field badSign
@[local cbv_eval] private theorem moreRows {m : Input} (z : Cursor m) :
    binary .lt (.word (row z)) (.word (rows m)) = some (.flag true) := by
  change some (Val.flag (decide (row z < rows m))) = _
  simp [show row z < rows m from z.hr]
@[local cbv_eval] private theorem weightBounds {m : Input} (z : Cursor m) :
    (guard (row z < (multipliers m).length) : Option Unit) = some () := by simp [guard,show row z < (multipliers m).length from z.hr]
@[local cbv_eval] private theorem getWeight {m : Input} (z : Cursor m) :
    (multipliers m)[row z]? = some (weight m (row z)) := weight_read _ _ z.hr
@[local cbv_eval] private theorem multiplyIndex {m : Input} (z : Cursor m) :
    binary .mul (.word (row z)) (.word (columns m)) = some (.word (rowStart m (row z))) :=
  checkedMul _ _ (index_fits _ _ _ z.hr z.hc).1
@[local cbv_eval] private theorem addIndex {m : Input} (z : Cursor m) :
    binary .add (.word (rowStart m (row z))) (.word (col z)) = some (.word (cellNumber m (row z) (col z))) :=
  checked_add _ _ (index_fits _ _ _ z.hr z.hc).2.1
@[local cbv_eval] private theorem multiplyTriple {m : Input} (z : Cursor m) :
    binary .mul (.word 3) (.word (cellNumber m (row z) (col z))) = some (.word (address m (row z) (col z))) :=
  checkedMul _ _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) (index_fits _ _ _ z.hr z.hc).2.2)
@[local cbv_eval] private theorem offsetOne {m : Input} (z : Cursor m) :
    binary .add (.word (address m (row z) (col z))) (.word 1) = some (.word (address m (row z) (col z)+1)) :=
  checked_add _ _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ 1) (index_fits _ _ _ z.hr z.hc).2.2)
@[local cbv_eval] private theorem offsetTwo {m : Input} (z : Cursor m) :
    binary .add (.word (address m (row z) (col z))) (.word 2) = some (.word (address m (row z) (col z)+2)) :=
  checked_add _ _ (index_fits _ _ _ z.hr z.hc).2.2

@[local cbv_eval] private theorem bounds0 {m : Input} (z : Cursor m) :
    (guard (address m (row z) (col z) < (cells m).length) : Option Unit) = some () := by
  have h : address m (row z) (col z)+0 < (cells m).length := address_in _ _ _ _ z.hr z.hc (by decide)
  simp only [Nat.add_zero] at h
  simp [guard, h]
@[local cbv_eval] private theorem bounds1 {m : Input} (z : Cursor m) :
    (guard (address m (row z) (col z)+1 < (cells m).length) : Option Unit) = some () := by
  have h : address m (row z) (col z)+1 < (cells m).length := address_in _ _ _ _ z.hr z.hc (by decide)
  simp [guard, h]
@[local cbv_eval] private theorem bounds2 {m : Input} (z : Cursor m) :
    (guard (address m (row z) (col z)+2 < (cells m).length) : Option Unit) = some () := by
  have h : address m (row z) (col z)+2 < (cells m).length := address_in _ _ _ _ z.hr z.hc (by decide)
  simp [guard, h]
@[local cbv_eval] private theorem read0 {m : Input} (z : Cursor m) :
    (cells m)[address m (row z) (col z)]? = some (field m (row z) (col z) 0) := field_read _ _ _ 0 z.hr z.hc (by decide)
@[local cbv_eval] private theorem read1 {m : Input} (z : Cursor m) :
    (cells m)[address m (row z) (col z)+1]? = some (field m (row z) (col z) 1) := field_read _ _ _ 1 z.hr z.hc (by decide)
@[local cbv_eval] private theorem read2 {m : Input} (z : Cursor m) :
    (cells m)[address m (row z) (col z)+2]? = some (field m (row z) (col z) 2) := field_read _ _ _ 2 z.hr z.hc (by decide)
@[local cbv_eval] private theorem signGreater (n : Nat) :
    binary .gt (.word n) (.word 1) = some (.flag (badSign n)) := rfl

theorem read_weight (p : Nat → Option Fn) (pid fuel : Nat) {m : Input} (z : Cursor m)
    (pos neg : List Nat) (a b : Nat) (wide : Bool) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+6) (frame m (row z) (col z) pos neg a b wide s) (Matrix.rowLoop pid :: tail) =
    Matrix.result p fuel (frame m (row z) (col z) pos neg a b wide
      (weightState m (row z) s (Val.word (weight m (row z)) != Val.word 0)))
      (Matrix.weightChoice pid :: (Matrix.nextRow ++ Matrix.rowLoop pid :: tail)) := by cbv

theorem read_fields (p : Nat → Option Fn) (pid fuel : Nat) {m : Input} (z : Cursor m)
    (pos neg : List Nat) (a b : Nat) (wide : Bool) (s : Scratch) (tail : List Stmt) :
    let start := weightState m (row z) s true
    let tested := fieldsState m (row z) (col z) start (badSign (field m (row z) (col z) 0))
    Matrix.result p (fuel+13) (frame m (row z) (col z) pos neg a b wide start)
      (Matrix.weightChoice pid :: (Matrix.nextRow ++ tail)) =
    Matrix.result p fuel (frame m (row z) (col z) pos neg a b wide tested)
      (Matrix.checkSign ++ Matrix.classify ++ Matrix.addRow pid ++ (Matrix.nextRow ++ tail)) := by cbv
theorem skip_weight (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (r c : Nat)
    (pos neg : List Nat) (a b : Nat) (wide : Bool) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+1) (frame m r c pos neg a b wide (weightState m r s false))
      (Matrix.weightChoice pid :: tail) =
    Matrix.result p fuel (frame m r c pos neg a b wide (weightState m r s false)) tail := by cbv

theorem check_sign (p : Nat → Option Fn) (fuel : Nat) (m : Input) (r c : Nat)
    (pos neg : List Nat) (a b : Nat) (wide : Bool) (s : Scratch) (tail : List Stmt) (bad : Bool) :
    Matrix.result p (fuel+2) (frame m r c pos neg a b wide (fieldsState m r c s bad))
      (Matrix.checkSign ++ tail) =
    if bad then some (.flag false)
    else Matrix.result p (fuel+1) (frame m r c pos neg a b wide (fieldsState m r c s false)) tail := by
  cases bad <;> cbv

end
end NativeProof.MatrixRead
