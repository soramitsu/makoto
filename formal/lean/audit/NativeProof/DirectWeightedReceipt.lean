import audit.NativeProof.DirectPairReceipt
import audit.NativeProof.HostMatrix

namespace NativeProof.DirectWeightedReceipt
open EvidenceReplay

abbrev Selected := List (Nat × List Int)

private def select (ps : HostMatrixSource.Pairs) : Selected :=
  ps.filterMap fun (r,w) =>
    if w.toNat = 0 then none else some (w.toNat,r.map BitVec.toInt)

/-- Preserve row order and read each weight at its full-matrix position. -/
def active (m : Matrix) (ws : Weights) : Selected := select (m.zip ws)

def aligned (width : Nat) (m : Matrix) (ws : Weights) : Bool :=
  !m.isEmpty && decide (m.length = ws.length ∧ m.length * (width+1) ≤ 65536) &&
    m.all (fun r => r.length == width+1)

private def row (r : List Int) : Row := fun j => r[j]?.getD 0

def liftRows (rs : Selected) : WeightedRows := rs.map fun p => (p.1,row p.2)

private theorem selected_original (ps : HostMatrixSource.Pairs) :
    liftRows (select ps) = MatrixTransport.picked (HostMatrix.original ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨r,w⟩ := p
    by_cases zero : w.toNat = 0
    · simpa [liftRows,select,HostMatrix.original,MatrixTransport.picked,zero] using ih
    · have same : row (r.map BitVec.toInt) = HostMatrix.sourceRow r := by
        funext j
        simp [row,HostMatrix.sourceRow,List.getElem?_map]
      simpa [liftRows,select,HostMatrix.original,MatrixTransport.picked,zero,same] using ih

/-- This is the same weighted system the production-derived host sends. -/
theorem dispatch (m : Matrix) (ws : Weights) (data chosen : List Nat) (cols : Nat)
    (called : HostMatrixSource.build m ws = .invoke data chosen cols) :
    chosen = (liftRows (active m ws)).map Prod.fst ∧
      data = MatrixTransport.flatten cols (liftRows (active m ws)) := by
  have h := HostMatrix.dispatch m ws called
  simpa only [active,selected_original] using h.2.2.2.2

/-- Rectangular, aligned input within the host cell budget dispatches
exactly the selected multipliers and their encoded rows. -/
theorem aligned_call (width : Nat) (m : Matrix) (ws : Weights) (good : aligned width m ws = true) :
    HostMatrixSource.build m ws =
      .invoke (MatrixTransport.flatten (width+1) (liftRows (active m ws)))
        ((liftRows (active m ws)).map Prod.fst) (width+1) := by
  cases m with
  | nil => simp [aligned] at good
  | cons r tail =>
    let m := r :: tail
    have valid : (m.length = ws.length ∧ m.length*(width+1) ≤ 65536) ∧
        ∀ row ∈ m, row.length = width+1 := by simpa [aligned,m] using good
    have widthAt := valid.2 r (by simp [m])
    have cap := (Nat.le_div_iff_mul_le (by omega : 0 < width+1)).mpr valid.1.2
    have rect : m.any (fun row => row.length != width+1) = false := by
      simpa using valid.2
    let output := HostMatrixSource.emit (m.zip ws) [] []
    have call : HostMatrixSource.build m ws = .invoke output.1 output.2 (width+1) := by
      change HostMatrixSource.build (r::tail) ws = _
      simp only [HostMatrixSource.build,widthAt]
      change (if (width+1 == 0 || m.length != ws.length || m.any (fun row => row.length != width+1)) then _
        else if m.length > 65536 / (width+1) then _ else _) = _
      have room : ¬65536 / (width+1) < ws.length := valid.1.1 ▸ Nat.not_lt.mpr cap
      simp [valid.1.1,rect,room,output]
      exact ⟨rfl,rfl⟩
    obtain ⟨w,h⟩ := dispatch m ws _ _ _ call
    rw [w,h] at call
    exact call

def checkTotal (width : Nat) (rs : Selected) : Bool :=
  let total := weighted (liftRows rs)
  decide (total 0 < 0) && (List.range width).all (fun j => total (j+1) == 0)

private theorem shift_dot (r : Row) (xs : List Int) (n : Nat) :
    dot (fun j => r (j+1)) n xs = dot r (n+1) xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp [dot,ih]

private theorem finite_dot (rs xs : List Int) :
    dot (row rs) 0 xs = DirectPairReceipt.dot rs xs := by
  induction xs generalizing rs with
  | nil => cases rs <;> rfl
  | cons x xs ih =>
    cases rs with
    | nil =>
      exact dot_zero (row []) 0 (x::xs) (by intro i _ _; simp [row])
    | cons r rs =>
      change r*x + dot (row (r::rs)) 1 xs = r*x + DirectPairReceipt.dot rs xs
      rw [←shift_dot _ _ 0]
      exact congrArg (r*x+·) (ih rs)

theorem finite_value (r xs : List Int) : value (row r) xs = DirectPairReceipt.value r xs := by
  cases r with
  | nil =>
    have noCells := dot_zero (row []) 1 xs (by intro i _ _; simp [row])
    simpa [value,DirectPairReceipt.value,DirectPairReceipt.dot,row] using noCells
  | cons c r =>
    change c + dot (row (c::r)) 1 xs = c + DirectPairReceipt.dot r xs
    rw [←shift_dot _ _ 0]
    exact congrArg (c+·) (finite_dot r xs)

theorem total_sound (width : Nat) (rs : Selected) (good : checkTotal width rs = true)
    (xs : List Int) (size : xs.length = width)
    (holds : ∀ p ∈ rs, 0 ≤ DirectPairReceipt.value p.2 xs) : False := by
  obtain ⟨neg,zeros⟩ := Bool.and_eq_true_iff.mp good
  have neg' : weighted (liftRows rs) 0 < 0 := of_decide_eq_true neg
  have positive := weighted_nonneg (liftRows rs) xs (by
    intro p hp
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hp
    exact (finite_value t.2 xs).symm ▸ holds t mem)
  have zero := dot_zero (weighted (liftRows rs)) 1 xs (by
    intro i lo hi
    cases i with
    | zero => omega
    | succ j =>
      have mem : j ∈ List.range width := List.mem_range.mpr (by omega)
      exact beq_iff_eq.mp (List.all_eq_true.mp zeros j mem))
  unfold value at positive
  omega

/-- Decode, bind the canonical bytes to the original identity and selector,
then compare the sum of the nonzero weighted rows against zero in every column. -/
def readWeighted (e : Expected) (bytes : Bytes) (width : Nat) (m : Matrix) : Option Selected := do
  let c ← EvidenceRead.read bytes
  guard (c.toExpected = e ∧ c.translation = .direct ∧
    c.parts.isEmpty ∧ c.steps.isEmpty ∧ c.cuts.isEmpty ∧ EvidenceWire.canonical c = some bytes)
  let [ws] := c.weights | none
  guard (aligned width m ws)
  let rs := active m ws
  guard (checkTotal width rs)
  return rs

theorem verified (e : Expected) (bytes : Bytes) (width : Nat) (m : Matrix) (ws : Weights) (rs : Selected)
    (base : e.base.length = 32) (goal : e.goal.length = 32)
    (canonical : EvidenceWire.canonical (DirectPairReceipt.direct e ws) = some bytes)
    (alignment : aligned width m ws = true) (picked : active m ws = rs)
    (total : checkTotal width rs = true) :
    readWeighted e bytes width m = some rs := by
  have decoded := EvidenceRoundtrip.read_canonical (DirectPairReceipt.direct e ws) bytes base goal canonical
  simp [readWeighted,decoded,DirectPairReceipt.direct] at canonical ⊢
  simp [canonical,alignment,picked,total,guard]

theorem checked (e : Expected) (bytes : Bytes) (width : Nat) (m : Matrix) (rs : Selected)
    (ok : readWeighted e bytes width m = some rs) (xs : List Int) (size : xs.length = width)
    (holds : ∀ p ∈ rs, 0 ≤ DirectPairReceipt.value p.2 xs) : False := by
  simp only [readWeighted,bind,Option.bind_eq_some_iff,pure] at ok
  obtain ⟨c,_,_,_,h⟩ := ok
  split at h
  · simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨_,_,_,yes,rfl⟩ := h
    exact total_sound width _ (by simpa [guard] using yes) xs size holds
  · contradiction

theorem appended (e : Expected) (bytes : Bytes) (width : Nat) (m : Matrix) (b : UInt8) (bad : b ≠ 125) :
    readWeighted e (bytes ++ [b]) width m = none := by
  cases h : readWeighted e (bytes ++ [b]) width m with
  | none => rfl
  | some rs =>
    simp only [readWeighted,bind,Option.bind_eq_some_iff] at h
    obtain ⟨c,_,_,bound,_⟩ := h
    have valid : c.toExpected = e ∧ c.translation = .direct ∧
        c.parts.isEmpty ∧ c.steps.isEmpty ∧ c.cuts.isEmpty ∧ EvidenceWire.canonical c = some (bytes ++ [b]) := by
      simpa [guard] using bound
    have enc := valid.2.2.2.2.2
    simp only [EvidenceWire.canonical,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at enc
    obtain ⟨_,_,_,_,same⟩ := enc
    have last := congrArg List.getLast? same
    rw [EvidenceRoundtrip.last_byte] at last
    exact False.elim (bad (by simpa using last.symm))

end NativeProof.DirectWeightedReceipt
