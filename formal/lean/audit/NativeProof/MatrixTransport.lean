import audit.NativeProof.MatrixWire

namespace NativeProof.MatrixTransport
open MatrixWire

/-- Sign, low and high u64 words emitted for one signed coefficient. -/
def digit (z : Int) : Nat → Nat
  | 0 => if z<0 then 1 else 0
  | 1 => (transport z).lo
  | 2 => (transport z).hi
  | _ => 0

def encodeRow (r : Row) (c : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => digit (r c) 0 :: digit (r c) 1 :: digit (r c) 2 :: encodeRow r (c+1) n

theorem rowLength (r : Row) (c n : Nat) : (encodeRow r c n).length=3*n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [encodeRow,List.length_cons,ih]; omega

theorem rowField (r : Row) (start n c j : Nat) (within : c<n) (part : j<3) :
    (encodeRow r start n)[3*c+j]? = some (digit (r (start+c)) j) := by
  induction n generalizing c start with
  | zero => omega
  | succ n ih =>
    cases c with
    | zero =>
      obtain rfl | rfl | rfl : j=0 ∨ j=1 ∨ j=2 := by omega
      all_goals rfl
    | succ c =>
      rw [show 3*(c+1)+j=(3*c+j)+1+1+1 by omega]
      simp only [encodeRow,List.getElem?_cons_succ]
      exact (by simpa only [Nat.add_assoc,Nat.add_comm 1 c] using ih (start+1) c (by omega))

/-- The transport visits a selected row in column order before emitting the next row. -/
def flatten (cols : Nat) (rs : WeightedRows) := rs.flatMap (fun p => encodeRow p.2 0 cols)

theorem flattenField (cols : Nat) (rs : WeightedRows) (i c j : Nat) (p : Nat × Row)
    (selected : rs[i]? = some p) (within : c<cols) (part : j<3) :
    (flatten cols rs)[3*(i*cols+c)+j]? = some (digit (p.2 c) j) := by
  induction rs generalizing i with
  | nil => simp at selected
  | cons a rs ih =>
    simp only [flatten,List.flatMap_cons]
    cases i with
    | zero =>
      have h : a=p := Option.some.inj selected
      subst a
      rw [List.getElem?_append_left (by rw [rowLength]; simp only [Nat.zero_mul,Nat.zero_add]; omega)]
      simpa only [Nat.zero_mul,Nat.zero_add] using rowField p.2 0 cols c j within part
    | succ i =>
      have offset : 3*((i+1)*cols+c)+j=3*cols+(3*(i*cols+c)+j) := by
        rw [Nat.add_mul,Nat.one_mul]; omega
      rw [offset,List.getElem?_append_right (by rw [rowLength]; omega),rowLength,Nat.add_sub_cancel_left]
      exact ih i selected

def picked (rs : WeightedRows) := rs.filter (fun p => p.1 != 0)

theorem decodeField (m : Input) (rs : WeightedRows)
    (wordsMatch : cells m=flatten (columns m) (picked rs)) (i c : Nat)
    (within : c<columns m) (p : Nat × Row) (select : (picked rs)[i]? = some p) :
    (cell m i c).integer = p.2 c := by
  have fields (j : Nat) (part : j<3) : field m i c j=digit (p.2 c) j := by
    unfold field address cellNumber rowStart
    rw [wordsMatch,flattenField _ _ _ _ _ p select within part]
    rfl
  rw [← transport_exact (p.2 c)]
  change (if decide (field m i c 0=1) then -((field m i c 1+2^64*field m i c 2:Nat):Int)
    else ((field m i c 1+2^64*field m i c 2:Nat):Int)) = _
  rw [fields 0 (by decide),fields 1 (by decide),fields 2 (by decide)]
  by_cases sign : p.2 c < 0 <;> simp [digit,transport,Cell.integer,Cell.magnitude,sign]

private theorem equalDot (a b : Row) (off : Nat) (xs : List Int)
    (same : ∀ k, off≤k → k<off+xs.length → a k=b k) :
    dot a off xs = dot b off xs := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at same
    simp only [dot]
    rw [same off (by omega) (by omega),ih (off+1) (fun k lo hi => same k (by omega) (by omega))]

/-- Flattening the exact selected rows lets a valuation satisfying the original
rows satisfy every row decoded from the raw arguments, including constant-only rows. -/
theorem reflects (m : Input) (rs : WeightedRows) (rowsMatch : multipliers m=(picked rs).map Prod.fst)
    (wordsMatch : cells m=flatten (columns m) (picked rs)) (xs : List Int)
    (width : xs.length+1=columns m) (allRows : ∀ p ∈ rs, 0 ≤ value p.2 xs) :
    ∀ q ∈ decoded (full m), 0 ≤ value q.2 xs := by
  intro q member
  obtain ⟨_,hmem,rfl⟩ := List.mem_map.mp member
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hmem
  have ri : i < rows m := by
    obtain ⟨j,hj,id⟩ := List.mem_range'.mp hi
    simp only [Nat.one_mul,Nat.zero_add] at id; omega
  have size : rows m=(picked rs).length := by
    change (multipliers m).length = _
    rw [rowsMatch,List.length_map]
  have inside : i < (picked rs).length := by omega
  let p := (picked rs)[i]
  have selected : (picked rs)[i]? = some p := List.getElem?_eq_getElem inside
  have src : p ∈ rs := (List.mem_filter.mp (List.getElem_mem inside)).1
  have atCol := decodeField m rs wordsMatch i
  have same (c : Nat) (inRange : c<columns m) : (cell m i c).integer = p.2 c :=
    atCol c inRange p selected
  have eq := equalDot (fun k => (cell m i k).integer) p.2 1 xs (fun k _ hi => same k (by omega))
  change 0 ≤ (cell m i 0).integer + dot (fun k => (cell m i k).integer) 1 xs
  rw [eq,same 0 m.colsPositive]
  exact allRows p src

end NativeProof.MatrixTransport
