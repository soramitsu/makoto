import audit.NativeProof.Kernel

/-! Exact integer semantics for multiplying observed premise rows and for using
independent columns for their monomials. The Rust term recognizer, sparse map
updates, checked resource exits and row emission have separate correspondence
obligations. -/
namespace NativeProof.Polynomial

abbrev Monomial := List Nat
abbrev Term := Int × Monomial
abbrev Poly := List Term

def monomial (env : Nat → Int) : Monomial → Int
  | [] => 1
  | a :: rest => env a * monomial env rest

theorem monomial_append (env : Nat → Int) (a b : Monomial) :
    monomial env (a ++ b) = monomial env a * monomial env b := by
  induction a with
  | nil => simp [monomial]
  | cons k rest ih => simp [monomial, ih, Int.mul_assoc]

theorem monomial_perm (env : Nat → Int) {a b : Monomial} (h : a.Perm b) :
    monomial env a = monomial env b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [monomial, ih]
  | swap x y rest => simp [monomial, ← Int.mul_assoc, Int.mul_comm (env x) (env y)]
  | trans _ _ a b => exact a.trans b

def evalTerm (env : Nat → Int) (t : Term) := t.1 * monomial env t.2

def eval (env : Nat → Int) : Poly → Int
  | [] => 0
  | t :: ts => evalTerm env t + eval env ts

def mulTerm (a b : Term) : Term :=
  (a.1*b.1, (a.2 ++ b.2).mergeSort (· ≤ ·))

theorem mulTerm_value (env : Nat → Int) (a b : Term) :
    evalTerm env (mulTerm a b) = evalTerm env a * evalTerm env b := by
  simp only [evalTerm, mulTerm]
  rw [monomial_perm env (List.mergeSort_perm _ _), monomial_append]
  ac_rfl

theorem eval_append (env : Nat → Int) (a b : Poly) :
    eval env (a ++ b) = eval env a + eval env b := by
  induction a with
  | nil => simp [eval]
  | cons t a ih => simp [eval, ih, Int.add_assoc]

theorem eval_scale (env : Nat → Int) (t : Term) (p : Poly) :
    eval env (p.map (mulTerm t)) = evalTerm env t * eval env p := by
  induction p with
  | nil => simp [eval]
  | cons u us ih => simp [eval, mulTerm_value, ih, Int.mul_add]

def multiply (a b : Poly) := a.flatMap (fun t => b.map (mulTerm t))

theorem multiply_value (env : Nat → Int) (a b : Poly) :
    eval env (multiply a b) = eval env a * eval env b := by
  induction a with
  | nil => simp [multiply, eval]
  | cons t ts ih =>
    change eval env (b.map (mulTerm t) ++ multiply ts b) = _
    rw [eval_append, eval_scale, ih, eval, Int.add_mul]

theorem merge_coefficients (env : Nat → Int) (m : Monomial) (a b : Int) :
    evalTerm env (a+b, m) = evalTerm env (a,m) + evalTerm env (b,m) := by
  simp [evalTerm, Int.add_mul]

theorem product_consequence (env : Nat → Int) (a b : Poly)
    (ha : 0 ≤ eval env a) (hb : 0 ≤ eval env b) : 0 ≤ eval env (multiply a b) := by
  rw [multiply_value]
  exact Int.mul_nonneg ha hb

theorem square_consequence (env : Nat → Int) (i : Nat) : 0 ≤ monomial env [i,i] := by
  simp only [monomial, Int.mul_one]
  by_cases h : 0 ≤ env i
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Normalized integer stride example, including the zero-stride endpoint. -/
theorem interval_stride (i n stride : Int) (hi : i < n) (hs : 0 ≤ stride) :
    i*stride + stride ≤ n*stride := by
  have bound : i+1 ≤ n := by omega
  simpa [Int.add_mul] using Int.mul_le_mul_of_nonneg_right bound hs

/-- Dense rows using arbitrary monomial columns always admit every concrete
source assignment embedded by evaluating those monomials. -/
def evalDense (env : Nat → Int) (r : Row) (j : Nat) : List Monomial → Int
  | [] => 0
  | m :: ms => r j * monomial env m + evalDense env r (j+1) ms

theorem dense_dot (env : Nat → Int) (r : Row) (j : Nat) (cols : List Monomial) :
    dot r j (cols.map (monomial env)) = evalDense env r j cols := by
  induction cols generalizing j with
  | nil => rfl
  | cons m ms ih => simp [dot, evalDense, ih]

theorem lift_contradiction (cols : List Monomial) (rows : List Row) (weights : List Nat)
    (accepted : Limbs.limbCertifies rows weights cols.length = true) (env : Nat → Int) :
    ¬ (∀ r ∈ rows, 0 ≤ r 0 + evalDense env r 1 cols) := by
  intro source
  have checked := Limbs.limbCertifies_sound _ _ _ accepted
  apply certifies_sound rows weights (cols.map (monomial env)) (by simpa using checked)
  intro r hr
  simpa only [value, dense_dot] using source r hr

end NativeProof.Polynomial
