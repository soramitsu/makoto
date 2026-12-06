import audit.NativeProof.StructuralIntern

namespace NativeProof.AffineAtom
open ScalarNodes ScalarConstruction StructuralIntern

/-- The inner unsigned loop in reduce_integer_row. -/
def euclid (a b : Nat) : Nat :=
  if b = 0 then a else euclid b (a % b)
termination_by b
decreasing_by apply Nat.mod_lt; omega

theorem euclid_gcd (a b : Nat) : euclid a b = Nat.gcd a b := by
  fun_induction euclid a b with
  | case1 a => simp
  | case2 a b _ ih => rw [ih, Prefix.euclidean_update a b]

/-- A divisor of one returns from the whole loop immediately. -/
def scan (prior : Nat) : List Int → Nat
  | [] => prior
  | x :: xs =>
    let d := euclid prior x.natAbs
    if d = 1 then 1 else scan d xs

theorem scan_exact (xs : List Int) (prior : Nat) :
    scan prior xs = Nat.gcd prior (Lean.Omega.IntList.gcd xs) := by
  induction xs generalizing prior with
  | nil => simp [scan]
  | cons x xs ih =>
    simp only [scan, euclid_gcd, Lean.Omega.IntList.gcd_cons, ← Nat.gcd_assoc]
    split
    next h => rw [h, Nat.gcd_one_left]
    next => exact ih _

def inWord (x : Int) : Prop := -(2^127) ≤ x ∧ x < 2^127

def signQuotient (x : Int) : Int := if x < 0 then -1 else 0

def reduce (c : Int) (a : List Int) : List Int :=
  let d := scan 0 a
  if d ≤ 1 then c :: a
  else if d < 2^127 then c / (d : Int) :: a.map (fun x => x.tdiv (d : Int))
  else (c :: a).map signQuotient

private theorem sign_quotient (x : Int) (d : Nat) (bounded : inWord x) (wide : 2^127 ≤ d) :
    signQuotient x = x / (d : Int) := by
  rcases bounded with ⟨lo,hi⟩
  have bound : (2^127 : Int) ≤ (d : Int) := by exact_mod_cast wide
  unfold signQuotient
  split
  · symm; apply Int.ediv_eq_neg_one_of_neg_of_le <;> omega
  · symm; apply Int.ediv_eq_zero_of_lt <;> omega

theorem reduce_exact (c : Int) (a xs : List Int) (bounds : ∀ x ∈ c :: a, inWord x) :
    0 ≤ value (Prefix.rowOf (reduce c a)) xs ↔ 0 ≤ value (Prefix.rowOf (c :: a)) xs := by
  simp only [reduce, scan_exact, Nat.gcd_zero_left]
  split
  · rfl
  next large =>
    have pos : 0 < (Lean.Omega.IntList.gcd a : Int) := by omega
    have exactRow := (Prefix.gcd_normalization c a xs pos).symm
    split
    · exact exactRow
    next wide =>
      have w : 2^127 ≤ Lean.Omega.IntList.gcd a := by omega
      have coeffs : a.map signQuotient = a.map (fun x => x.tdiv (Lean.Omega.IntList.gcd a : Int)) := by
        apply List.map_congr_left
        intro x xin
        rw [sign_quotient _ _ (bounds x (List.mem_cons_of_mem c xin)) w,
          Int.tdiv_eq_ediv_of_dvd (Lean.Omega.IntList.gcd_dvd a xin)]
      simpa only [List.map_cons, coeffs, sign_quotient c _ (bounds c (by simp)) w] using exactRow

def request (c : Int) (a : List Int) : Node (List Int) :=
  if a.all (· == 0) then .literal (decide (0 ≤ c)) else .atom (reduce c a)

private theorem zero_dot (a xs : List Int) (zero : a.all (· == 0) = true) :
    Lean.Omega.IntList.dot a xs = 0 := by
  induction a generalizing xs with
  | nil => simp
  | cons x a ih =>
    simp at zero
    rcases zero with ⟨rfl,z⟩
    cases xs with
    | nil => rfl
    | cons x xs => simp [Lean.Omega.IntList.dot_cons_cons, ih _ (by simpa using z)]

theorem request_meaning (c : Int) (a xs : List Int) (bounds : ∀ x ∈ c :: a, inWord x)
    (m : Nat → Bool) :
    meaning (fun raw => nonnegative xs (Prefix.rowOf raw)) m (request c a) =
      nonnegative xs (Prefix.rowOf (c::a)) := by
  unfold request
  split
  next zero => simp [meaning, nonnegative, Prefix.list_value, zero_dot a xs zero]
  next => simp [meaning, nonnegative, reduce_exact c a xs bounds]

/-- The caller supplies the raw i128 row. Constant folding, the two Euclidean
loops, the signed-cast cases and structural insertion compute its actual
leaf and ID. No normalized row or graph construction trace is an input. -/
theorem nonnegative_build (s : Arena (List Int)) (wf : WellFormed s)
    (c : Int) (a xs : List Int) (bounds : ∀ x ∈ c :: a, inWord x) :
    let q := request c a
    Build (nonnegative xs) (.atom (Prefix.rowOf (c :: a))) (StructuralProjection.graphMap Prefix.rowOf s.nodes)
      (StructuralProjection.graphMap Prefix.rowOf (insert s q).1.nodes) (insert s q).2 := by
  dsimp only
  have ready : InRange s.nodes (request c a) := by
    unfold request
    split <;> simp [InRange, refs]
  apply Build.atom (n := StructuralProjection.nodeMap Prefix.rowOf (request c a)) _ (finite_row_add s wf _ ready)
  intro m
  unfold request
  split
  next zero => simp [StructuralProjection.nodeMap, meaning, nonnegative, Prefix.list_value, zero_dot a xs zero]
  next => simp [StructuralProjection.nodeMap, meaning, nonnegative, reduce_exact c a xs bounds]

end NativeProof.AffineAtom
