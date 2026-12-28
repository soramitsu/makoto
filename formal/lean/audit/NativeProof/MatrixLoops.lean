import audit.NativeProof.MatrixEntry

namespace NativeProof.MatrixLoops
open CoreExec
open Comparison (Scratch Digits)
open MatrixWire
open ProductLoop (writes)
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

structure Column (m : Input) where
  i : Nat
  inside : i < columns m

def col {m : Input} (j : Column m) := j.i
def zeroDigits : Digits := ⟨0,0,0,0,0,0,0⟩
def zeros := Addition.normalized zeroDigits

/-- A column frame preserves the two inputs and their shape across every
iteration. Registers containing a preceding column's running sums are
overwritten at the head of the next column. -/
def outer (m : Input) (c : Nat) (s : Scratch) : Frame :=
  ((List.range 92).map (writes s [(0,.words (cells m)),(1,.words (multipliers m)),
    (2,.word (columns m)),(3,.word (rows m)),(18,.word c)])).toArray

private def saved (s : Scratch) (r : Nat) (pos neg : List Nat) (a b : Nat) (wide : Bool) := writes s
  [(20,.words pos),(21,.words neg),(22,.word a),(23,.word b),(24,.flag wide),(25,.word r)]

def afterRow (s : Scratch) (r : Nat) := writes s [(69,.word r),(70,.word (r+1))]
def afterColumn (s : Scratch) (c : Nat) := writes s [(90,.word c),(91,.word (c+1))]

section
attribute [local cbv_opaque] MatrixRead.row MatrixRead.col col rows columns cells multipliers
@[local cbv_eval] private theorem moreColumns {m : Input} (j : Column m) :
    binary .lt (.word (col j)) (.word (columns m)) = some (.flag true) := by
  change some (Val.flag (decide (col j < columns m))) = _
  simp [show col j < columns m from j.inside]
@[local cbv_eval] private theorem done (n : Nat) :
    binary .lt (.word n) (.word n) = some (.flag false) := by
  change some (Val.flag (decide (n<n))) = _
  simp
@[local cbv_eval] private theorem nextColumn {m : Input} (j : Column m) :
    binary .add (.word (col j)) (.word 1) = some (.word (col j+1)) := by
  apply checked_add
  have a : col j < columns m := j.inside
  have b := columns_bound m
  omega
@[local cbv_eval] private theorem nextRow {m : Input} (j : Cursor m) :
    binary .add (.word (MatrixRead.row j)) (.word 1) = some (.word (MatrixRead.row j+1)) := by
  apply checked_add
  have a : MatrixRead.row j < rows m := j.hr
  have b := rows_bound m
  omega

theorem column_begin (p : Nat → Option Fn) (aid pid gid fuel : Nat) {m : Input} (j : Column m)
    (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+9) (outer m (col j) s) (Matrix.columnLoop aid pid gid :: tail) =
    Matrix.result p fuel (MatrixRead.frame m 0 (col j) zeros zeros 0 0 false (writes s [(19,.flag true)]))
      (Matrix.rowLoop pid :: (Matrix.checkColumn aid gid ++ Matrix.nextCol ++ Matrix.columnLoop aid pid gid :: tail)) := by cbv

theorem column_end (p : Nat → Option Fn) (aid pid gid fuel : Nat) (m : Input) (s : Scratch) :
    Matrix.result p (fuel+4) (outer m (columns m) s) [Matrix.columnLoop aid pid gid,.ret (.const (.flag true))] =
    some (.flag true) := by cbv

theorem advance_row (p : Nat → Option Fn) (fuel : Nat) {m : Input} (j : Cursor m)
    (pos neg : List Nat) (a b : Nat) (wide : Bool) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+3) (MatrixRead.frame m (MatrixRead.row j) (MatrixRead.col j) pos neg a b wide s) (Matrix.nextRow ++ tail) =
    Matrix.result p fuel (MatrixRead.frame m (MatrixRead.row j+1) (MatrixRead.col j) pos neg a b wide (afterRow s (MatrixRead.row j))) tail := by cbv

theorem rows_done (p : Nat → Option Fn) (pid fuel : Nat) (m : Input) (c : Nat)
    (pos neg : List Nat) (a b : Nat) (wide : Bool) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+3) (MatrixRead.frame m (rows m) c pos neg a b wide s) (Matrix.rowLoop pid :: tail) =
    Matrix.result p fuel (MatrixRead.frame m (rows m) c pos neg a b wide (writes s [(26,.flag false)])) tail := by cbv

theorem advance_column (p : Nat → Option Fn) (fuel : Nat) {m : Input} (j : Column m)
    (pos neg : List Nat) (a b : Nat) (wide : Bool) (s : Scratch) (tail : List Stmt) :
    Matrix.result p (fuel+3) (MatrixRead.frame m (rows m) (col j) pos neg a b wide s) (Matrix.nextCol ++ tail) =
    Matrix.result p fuel (outer m (col j+1) (afterColumn (saved s (rows m) pos neg a b wide) (col j))) tail := by cbv
end

section
attribute [local cbv_opaque] columns rows cells multipliers MatrixEntry.quota MatrixEntry.triple MatrixEntry.size MatrixEntry.rowLimit
theorem initial_frame (m : Input) :
    ((List.range 92).map (MatrixEntry.scratch m)).toArray = outer m 0 (MatrixEntry.scratch m) := by cbv

end
end NativeProof.MatrixLoops
