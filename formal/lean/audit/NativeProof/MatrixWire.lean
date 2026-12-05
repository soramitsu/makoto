import audit.NativeProof.Matrix

namespace NativeProof.MatrixWire
open CoreExec
set_option maxRecDepth 65536

/-- The raw arguments delivered to contradiction. Each signed coefficient
occupies three consecutive words in a row-major rectangle. -/
structure Input where
  data : List Nat
  weights : List Nat
  cols : Nat
  rowsPositive : 0 < weights.length
  colsPositive : 0 < cols
  fits : weights.length * cols ≤ 65536
  shape : data.length = 3 * (weights.length * cols)
  dataWords : ∀ n ∈ data, n < 2^64
  weightWords : ∀ n ∈ weights, n < 2^64

def rows (m : Input) := m.weights.length
def columns (m : Input) := m.cols
def cells (m : Input) := m.data
def multipliers (m : Input) := m.weights
def rowStart (m : Input) (r : Nat) := r*columns m
def cellNumber (m : Input) (r c : Nat) := rowStart m r + c
def address (m : Input) (r c : Nat) := 3*cellNumber m r c
def weight (m : Input) (r : Nat) := (multipliers m)[r]?.getD 0
def field (m : Input) (r c j : Nat) := (cells m)[address m r c + j]?.getD 0

theorem rows_bound (m : Input) : rows m ≤ 65536 := by
  have lower := Nat.mul_le_mul_left m.weights.length (show 1 ≤ m.cols from m.colsPositive)
  simp only [Nat.mul_one] at lower
  exact Nat.le_trans lower m.fits
theorem columns_bound (m : Input) : columns m ≤ 65536 := by
  have lower := Nat.mul_le_mul_right m.cols (show 1 ≤ m.weights.length from m.rowsPositive)
  simp only [Nat.one_mul] at lower
  exact Nat.le_trans lower m.fits

structure Cursor (m : Input) where
  row : Nat
  column : Nat
  hr : row < rows m
  hc : column < columns m

theorem cell_in (m : Input) (r c : Nat) (hr : r < rows m) (hc : c < columns m) :
    cellNumber m r c < rows m * columns m := by
  have a := Nat.mul_le_mul_right (columns m) (show r+1 ≤ rows m by omega)
  simp only [Nat.add_mul, Nat.one_mul] at a
  unfold cellNumber rowStart
  omega

theorem address_in (m : Input) (r c j : Nat) (hr : r < rows m) (hc : c < columns m) (hj : j < 3) :
    address m r c + j < (cells m).length := by
  have a := cell_in m r c hr hc
  change 3*cellNumber m r c+j < m.data.length
  rw [m.shape]
  change 3*cellNumber m r c+j < 3*(rows m*columns m)
  omega

theorem weight_read (m : Input) (r : Nat) (hr : r < rows m) :
    (multipliers m)[r]? = some (weight m r) := by
  have h : r < (multipliers m).length := hr
  simp [weight, List.getElem?_eq_getElem h]

theorem field_read (m : Input) (r c j : Nat) (hr : r < rows m) (hc : c < columns m) (hj : j<3) :
    (cells m)[address m r c + j]? = some (field m r c j) := by
  simp [field, List.getElem?_eq_getElem (address_in _ _ _ _ hr hc hj)]

theorem weight_fits (m : Input) (r : Nat) (hr : r < rows m) : weight m r < 2^64 :=
  m.weightWords _ (List.mem_of_getElem? (weight_read _ _ hr))

theorem field_fits (m : Input) (r c j : Nat) (hr : r < rows m) (hc : c < columns m) (hj : j<3) :
    field m r c j < 2^64 :=
  m.dataWords _ (List.mem_of_getElem? (field_read _ _ _ _ hr hc hj))

/-- In-scope address and capacity calculations fit checked unsigned Core
arithmetic under the actual row-times-column bound at kernel entry. -/
theorem index_fits (m : Input) (r c : Nat) (hr : r < rows m) (hc : c < columns m) :
    rowStart m r < 2^64 ∧ cellNumber m r c < 2^64 ∧ address m r c + 2 < 2^64 := by
  have a := cell_in m r c hr hc
  have b : rows m*columns m ≤ 65536 := m.fits
  unfold address cellNumber at *
  omega

/-- Resolve the sign and both magnitude words in the same order used by
the Rust-to-Makoto transport. A checked nonzero-weight row can only use
a sign of zero or one. -/
def cell (m : Input) (r c : Nat) : Cell :=
  ⟨decide (field m r c 0 = 1),field m r c 1,field m r c 2⟩

def wire (m : Input) (r n : Nat) : Wire :=
  (List.range' r n).map fun i => (weight m i, cell m i)

def full (m : Input) := wire m 0 (rows m)

theorem head (m : Input) (r n : Nat) :
    wire m r (n+1) = (weight m r,cell m r) :: wire m (r+1) n := by
  simp [wire,List.range'_succ]

theorem tail_total (m : Input) (r c n : Nat) (negative : Bool) :
    subtotal negative (wire m r (n+1)) c =
      (if (cell m r c).negative = negative then weight m r * (field m r c 1 + 2^64*field m r c 2) else 0) +
        subtotal negative (wire m (r+1) n) c := by
  rw [head]
  rfl

theorem from_columns (m : Input) (xs : List Int) (width : xs.length+1 = columns m)
    (constant : subtotal false (full m) 0 < subtotal true (full m) 0)
    (cancel : ∀ c, 0 < c → c < columns m → subtotal false (full m) c = subtotal true (full m) c) :
    ¬ (∀ r ∈ decoded (full m), 0 ≤ value r.2 xs) := by
  apply check_sound
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨constant, fun j hj => by have h := cancel (j+1) (by omega) (by omega); simp [h]⟩

end NativeProof.MatrixWire
