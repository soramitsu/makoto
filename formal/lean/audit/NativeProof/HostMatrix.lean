import audit.NativeProof.HostMatrixSource
import audit.NativeProof.MatrixDriver

namespace NativeProof.HostMatrix
open HostMatrixSource MatrixTransport MatrixWire

/-- Unsigned absolute value uses the original 128 bits even for the most
negative signed integer, whose magnitude is not a positive i128. -/
theorem magnitude (x : Coeff) : x.abs.toNat = x.toInt.natAbs := by
  have bound := x.isLt
  rw [BitVec.toNat_abs, BitVec.toInt_eq_msb_cond]
  cases x.msb <;> simp <;> omega

theorem encoded_coefficient (x : Coeff) :
    fields x = [digit x.toInt 0, digit x.toInt 1, digit x.toInt 2] := by
  have bound := x.abs.isLt
  have high : x.abs.toNat / 2^64 < 2^64 := by omega
  rw [magnitude] at high
  have sign : x.msb = decide (x.toInt < 0) := by
    have h := x.isLt
    rw [BitVec.toInt_eq_msb_cond]
    cases x.msb <;> simp <;> omega
  simp only [fields,digit,transport,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt high,magnitude,sign,decide_eq_true_eq]

def sourceRow (r : List Coeff) : Row := fun n => (r[n]?.map BitVec.toInt).getD 0
def original (rs : Pairs) : WeightedRows := rs.map fun (r,w) => (w.toNat, sourceRow r)

private theorem row_at (r : List Coeff) (f : Row) (k : Nat)
    (atIndex : ∀ i, i < r.length → f (k+i) = sourceRow r i) :
    encodeRow f k r.length = r.flatMap fields := by
  induction r generalizing k with
  | nil => rfl
  | cons x xs ih =>
    have first := atIndex 0 (by simp)
    simp only [Nat.add_zero,sourceRow,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at first
    simp only [encodeRow,List.flatMap_cons, encoded_coefficient, List.cons_append,
      List.nil_append, first]
    rw [ih (k+1) (by
      intro i hi
      simpa [sourceRow,Nat.add_assoc,Nat.add_comm 1] using atIndex (i+1) (by simpa using hi))]

private theorem append_fields (r : List Coeff) (acc : List Nat) :
    r.foldl (fun a x => a ++ fields x) acc = acc ++ r.flatMap fields := by
  induction r generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

/-- The recursive traversal models both mutable vectors of the driver with arbitrary
initial contents. The zero branch leaves both alone. -/
theorem emitted (rs : Pairs) (cols : Nat) (rect : ∀ p ∈ rs, p.1.length = cols)
    (cs ws : List Nat) :
    emit rs cs ws =
      (cs ++ flatten cols (picked (original rs)), ws ++ (picked (original rs)).map Prod.fst) := by
  induction rs generalizing cs ws with
  | nil => simp [emit, original, picked, flatten]
  | cons p ps ih =>
    obtain ⟨r,w⟩ := p
    have rest := ih (fun p h => rect _ (List.mem_cons_of_mem _ h))
    have width : r.length = cols := rect (r,w) (by simp)
    have row : encodeRow (sourceRow r) 0 cols = r.flatMap fields := by
      rw [←width]; exact row_at _ _ _ (by simp)
    by_cases zero : w.toNat = 0
    · simp [emit,original,picked,zero] at rest ⊢
      exact rest _ _
    · simp [original,picked,flatten] at rest
      simp [emit,original,picked,zero,flatten,row]
      simpa [List.append_assoc] using rest (cs ++ r.flatMap fields) (ws ++ [w.toNat])

theorem ragged_or_empty (r : List Coeff) (rs : List (List Coeff)) (ws : List Weight)
    (ill : r.length=0 ∨ (r::rs).length≠ws.length ∨ ∃ s ∈ r::rs, s.length≠r.length) :
    build (r::rs) ws = .reject := by
  have : (r.length == 0 || (r::rs).length != ws.length ||
      (r::rs).any (fun s => s.length != r.length)) = true := by simpa [or_assoc] using ill
  simp only [build,this,if_true]

theorem dispatch (rows : List (List Coeff)) (ws : List Weight) {data chosen : List Nat} {cols : Nat}
    (called : build rows ws = .invoke data chosen cols) :
    cols > 0 ∧ rows.length = ws.length ∧ rows.length * cols ≤ 65536 ∧
      (∀ r ∈ rows, r.length = cols) ∧ chosen = (picked (original (rows.zip ws))).map Prod.fst ∧
      data = flatten cols (picked (original (rows.zip ws))) := by
  cases rows with
  | nil => cases called
  | cons r rs =>
    simp only [build] at called
    split at called
    · contradiction
    next h =>
      split at called
      · contradiction
      next fits =>
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true, not_or,
          not_exists, not_and, ne_eq, Classical.not_not] at h
        obtain ⟨⟨positive, length⟩,rect⟩ := h
        have zipped : ∀ p ∈ (r::rs).zip ws, p.1.length=r.length := fun p hp =>
          rect p.1 (List.of_mem_zip hp).1
        rw [emitted _ r.length zipped] at called
        cases called
        exact ⟨by omega, length, (Nat.le_div_iff_mul_le (by omega)).mp (by omega), rect, rfl, rfl⟩

private theorem flat_length (rs : WeightedRows) (cols : Nat) :
    (flatten cols rs).length = 3*(rs.length*cols) := by
  induction rs with
  | nil => simp [flatten]
  | cons p rs ih =>
    change (encodeRow p.2 0 cols ++ flatten cols rs).length = _
    rw [List.length_append,rowLength,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.add_comm]

private theorem word_fields (x : Coeff) : ∀ n ∈ fields x, n < 2^64 := by
  intro n hn
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl
  · split <;> decide
  · exact BitVec.isLt _
  · exact BitVec.isLt _

private theorem arguments_fit (rs : Pairs) (cs ws : List Nat)
    (cfit : ∀ n ∈ cs, n < 2^64) (wfit : ∀ n ∈ ws, n < 2^64) :
    (∀ n ∈ (emit rs cs ws).1, n < 2^64) ∧ (∀ n ∈ (emit rs cs ws).2, n < 2^64) := by
  induction rs generalizing cs ws with
  | nil => exact ⟨cfit,wfit⟩
  | cons p rs ih =>
    obtain ⟨r,w⟩ := p
    simp only [emit]
    split
    · apply ih
      · rw [append_fields]
        intro n hn
        rcases List.mem_append.mp hn with h | h
        · exact cfit n h
        · obtain ⟨x,_,inFields⟩ := List.mem_flatMap.mp h
          exact word_fields x n inFields
      · intro n hn
        rcases List.mem_append.mp hn with h | h
        · exact wfit n h
        · exact (List.mem_singleton.mp h) ▸ w.isLt
    · exact ih _ _ cfit wfit

theorem as_input (rows : List (List Coeff)) (ws : List Weight) {data chosen : List Nat} {cols : Nat}
    (called : build rows ws = .invoke data chosen cols) (nonempty : chosen ≠ []) :
    ∃ m : Input, cells m = data ∧ multipliers m = chosen ∧ columns m = cols := by
  obtain ⟨pos,_,fits,rect,weights,words⟩ := dispatch rows ws called
  let pairs := rows.zip ws
  have pickedRect := fun (p : List Coeff × Weight) (hp : p ∈ pairs) =>
    rect p.1 (List.of_mem_zip hp).1
  have raw := emitted pairs cols pickedRect [] []
  have allFit := arguments_fit pairs [] [] (by simp) (by simp)
  rw [raw] at allFit
  simp only [List.nil_append] at allFit
  have count : chosen.length = (picked (original pairs)).length := by rw [weights,List.length_map]
  have within : (picked (original pairs)).length ≤ rows.length := by
    exact Nat.le_trans (List.length_filter_le _ _) (by simpa [original,pairs] using Nat.min_le_left rows.length ws.length)
  exact ⟨⟨data,chosen,cols,List.length_pos_iff.mpr nonempty,pos,
    Nat.le_trans (Nat.mul_le_mul_right cols (Nat.le_trans (Nat.le_of_eq count) within)) fits,
    by rw [words,flat_length,count],
    by simpa [words] using allFit.1,
    by simpa [weights] using allFit.2⟩, rfl,rfl,rfl⟩

/-- The interpreter stores a zero-extended u64 or 64-bit usize in an i128.
This cast is exact for every input, independently of the cell bound. -/
theorem widen_word (w : BitVec 64) : (w.setWidth 128).toInt = (w.toNat : Int) := by
  have bound := w.isLt
  have cast : (w.setWidth 128).toNat = w.toNat := by
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [cast]; omega),cast]

theorem column_cast (rows : List (List Coeff)) (ws : List Weight) {data chosen : List Nat} {cols : Nat}
    (called : build rows ws = .invoke data chosen cols) :
    ((BitVec.ofNat 64 cols).setWidth 128).toInt = (cols : Int) := by
  have h := (dispatch rows ws called).2.2.1
  have hasRow : 1 ≤ rows.length := by cases rows <;> simp_all [build]
  have bound := Nat.le_trans (Nat.mul_le_mul_right cols hasRow) h
  rw [widen_word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by simp only [Nat.one_mul] at bound; omega)]

open CoreExec

private theorem empty_weights (p : Nat → Option Fn) (id aid pid gid fuel : Nat)
    (entry : p id = some (Matrix.compiled aid pid gid)) (data : List Nat) (cols : Nat) :
    observe p (fuel+160) id [.words data,.words [],.word cols] none = some (.flag false,none) := by
  unfold observe
  rw [entry]
  cbv

/-- Acceptance of the lifted host invocation in the independently verified
Core evaluator refutes the original signed rows, even with all weights zero. -/
theorem signed (p : Nat → Option Fn) (id aid pid gid fuel : Nat)
    (entry : p id=some (Matrix.compiled aid pid gid)) (adder : p aid=some Addition.compiled)
    (product : p pid=some (Product.compiled aid)) (cmp : p gid=some Comparison.compiled)
    (rows : List (List Coeff)) (ws : List Weight) (data chosen : List Nat) (cols : Nat)
    (called : build rows ws = .invoke data chosen cols) (xs : List Int) (width : xs.length+1=cols)
    (accepted : observe p fuel id [.words data,.words chosen,.word cols] none=some (.flag true,none)) :
    ¬ (∀ r ∈ rows, 0 ≤ value (sourceRow r) xs) := by
  by_cases empty : chosen = []
  · subst chosen
    have impossible := extend_observe p fuel 160 id _ _ _ accepted
    rw [empty_weights p id aid pid gid fuel entry] at impossible
    contradiction
  obtain ⟨m,cellsEq,weightsEq,widthEq⟩ := as_input rows ws called empty
  obtain ⟨_,_,_,_,weights,words⟩ := dispatch rows ws called
  apply fun satisfied => MatrixDriver.signed p id aid pid gid entry adder product cmp m
    (original (rows.zip ws)) (weightsEq.trans weights) (by simpa [widthEq,cellsEq] using words)
    xs (width.trans widthEq.symm) fuel (by simpa [cellsEq,weightsEq,widthEq] using accepted) ?_
  intro q h
  obtain ⟨pair,member,rfl⟩ := List.mem_map.mp h
  exact satisfied _ (List.of_mem_zip member).1

end NativeProof.HostMatrix
