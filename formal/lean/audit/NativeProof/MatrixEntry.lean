import audit.NativeProof.MatrixRead

namespace NativeProof.MatrixEntry
open CoreExec MatrixWire
open Comparison (Scratch)
open ProductLoop (writes)
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def quota (m : Input) := 65536 / rows m
def triple (m : Input) := 3*rows m
def size (m : Input) := triple m * columns m
def rowLimit (m : Input) := 18446744073709551615 / columns m
def initial (m : Input) : Frame :=
  #[Val.words (cells m),.words (multipliers m),.word (columns m)] ++ Array.replicate 89 .unset
def scratch (m : Input) : Scratch := writes (fun _ => .unset)
  [(0,.words (cells m)),(1,.words (multipliers m)),(2,.word (columns m)),(3,.word (rows m)),
   (4,.flag false),(5,.flag false),(6,.flag false),(7,.flag false),(8,.flag false),(9,.flag false),
   (10,.word (quota m)),(11,.flag false),(12,.word (triple m)),(13,.word (rowLimit m)),(14,.flag false),
   (15,.word (size m)),(16,.word (size m)),(17,.flag false),(18,.word 0)]

theorem size_eq (m : Input) : (cells m).length = size m := by
  simpa [cells,size,triple,rows,columns,Nat.mul_assoc] using m.shape
private theorem size_fit (m : Input) : size m < 2^64 := by
  have := m.fits
  simp only [size,triple,rows,columns,Nat.mul_assoc]
  omega

private theorem observe_value (p : Nat → Option Fn) (fuel id : Nat) (args : List Val)
    (f : Fn) (fr : Frame) (found : p id = some f) (bound : CoreExec.bind f args = some fr) :
    observe p fuel id args none = (Matrix.result p fuel fr f.body).map (fun v => (v,none)) := by
  unfold observe
  rw [found]
  change (do
    let starting ← CoreExec.bind f args
    let (v, _) ← run p fuel starting f.body
    return (v, (none : Option Val))) = _
  rw [bound]
  cases answer : run p fuel fr f.body <;> simp [Matrix.result,answer]

theorem count (p : Nat → Option Fn) (id aid pid gid fuel : Nat) (hfn : p id = some (Matrix.compiled aid pid gid))
    (m : Input) :
    observe p fuel id [.words (cells m),.words (multipliers m),.word (columns m)] none =
    (Matrix.result p fuel (initial m) (Matrix.entry ++ [Matrix.columnLoop aid pid gid,.ret (.const (.flag true))])).map
      (fun v => (v,none)) := by
  exact observe_value _ _ _ _ _ _ hfn (by cbv)

section
attribute [local cbv_opaque] rows columns cells multipliers size triple quota rowLimit
@[local cbv_eval] private theorem weightsLen (m : Input) : (multipliers m).length = rows m := rfl
@[local cbv_eval] private theorem cellsLen (m : Input) : (cells m).length = size m := size_eq m
@[local cbv_eval] private theorem readRows (m : Input) :
    (guard (rows m < 2^64) : Option Unit) = some () := by
  have bound := rows_bound m
  simp [guard,show rows m < 2^64 by omega]
@[local cbv_eval] private theorem readCells (m : Input) :
    (guard (size m < 2^64) : Option Unit) = some () := by simp [guard,show size m < 18446744073709551616 from size_fit m]
@[local cbv_eval] private theorem notEmpty (m : Input) :
    binary .eq (.word (rows m)) (.word 0) = some (.flag false) := by
  have h : rows m ≠ 0 := Nat.ne_of_gt m.rowsPositive
  simp [binary,h]
@[local cbv_eval] private theorem maxRows (m : Input) :
    binary .gt (.word (rows m)) (.word 65536) = some (.flag false) := by
  change some (Val.flag (decide (65536 < rows m))) = _
  simp [Nat.not_lt_of_ge (rows_bound m)]
@[local cbv_eval] private theorem hasCols (m : Input) :
    binary .eq (.word (columns m)) (.word 0) = some (.flag false) := by
  have h : columns m ≠ 0 := Nat.ne_of_gt m.colsPositive
  simp [binary,h]
@[local cbv_eval] private theorem capacity (m : Input) :
    binary .div (.word 65536) (.word (rows m)) = some (.word (quota m)) := by
  change ((do guard (rows m ≠ 0); guard (quota m < 2^64); return Val.word (quota m)) : Option Val) = _
  have hi : quota m ≤ 65536 := Nat.div_le_self _ _
  simp [guard, show rows m ≠ 0 from Nat.ne_of_gt m.rowsPositive,show quota m < 2^64 by omega]
@[local cbv_eval] private theorem capacityOK (m : Input) :
    binary .gt (.word (columns m)) (.word (quota m)) = some (.flag false) := by
  have h : columns m ≤ quota m := (Nat.le_div_iff_mul_le m.rowsPositive).2 (by change m.cols*m.weights.length ≤ 65536; rw [Nat.mul_comm]; exact m.fits)
  change some (Val.flag (decide (quota m < columns m))) = _
  simp [Nat.not_lt_of_ge h]
@[local cbv_eval] private theorem maxCols (m : Input) :
    binary .gt (.word (columns m)) (.word 65536) = some (.flag false) := by
  change some (Val.flag (decide (65536 < columns m))) = _
  simp [Nat.not_lt_of_ge (columns_bound m)]
@[local cbv_eval] private theorem quotient (m : Input) :
    binary .div (.word 18446744073709551615) (.word (columns m)) = some (.word (rowLimit m)) := by
  change ((do guard (columns m ≠ 0); guard (rowLimit m < 2^64); return Val.word (rowLimit m)) : Option Val) = _
  have hi : rowLimit m ≤ 18446744073709551615 := Nat.div_le_self _ _
  simp [guard, show columns m ≠ 0 from Nat.ne_of_gt m.colsPositive,show rowLimit m < 2^64 by omega]
@[local cbv_eval] private theorem tripleFits (m : Input) :
    binary .gt (.word (triple m)) (.word (rowLimit m)) = some (.flag false) := by
  have fit : triple m * columns m < 2^64 := size_fit m
  have h : triple m ≤ rowLimit m := (Nat.le_div_iff_mul_le (show 0 < columns m from m.colsPositive)).2 (by omega)
  change some (Val.flag (decide (rowLimit m < triple m))) = _
  simp [Nat.not_lt_of_ge h]
@[local cbv_eval] private theorem timesThree (m : Input) :
    binary .mul (.word 3) (.word (rows m)) = some (.word (triple m)) := by
  change ((do guard (triple m < 2^64); return Val.word (triple m)) : Option Val) = _
  have bound := rows_bound m
  simp [guard,show triple m < 2^64 by unfold triple; omega]
@[local cbv_eval] private theorem timesCols (m : Input) :
    binary .mul (.word (triple m)) (.word (columns m)) = some (.word (size m)) := by
  change ((do guard (size m < 2^64); return Val.word (size m)) : Option Val) = _
  simp [guard,show size m < 18446744073709551616 from size_fit m]
@[local cbv_eval] private theorem correctSize (m : Input) :
    binary .ne (.word (size m)) (.word (size m)) = some (.flag false) := by simp [binary,bne]

theorem accepted_input (p : Nat → Option Fn) (fuel : Nat) (m : Input) (tail : List Stmt) :
    Matrix.result p (fuel+23) (initial m) (Matrix.entry ++ tail) =
    Matrix.result p fuel ((List.range 92).map (scratch m)).toArray tail := by cbv
end
end NativeProof.MatrixEntry
