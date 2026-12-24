import LoanLengthsSource

/-! Arithmetic for successive plain-array writes. Columns alternate
    between array lengths and saved indices. The selector uses all
    preceding index equalities, machine ranges, successful checks and
    update-length equalities. The previous indices need not be distinct. -/
namespace Makoto.S1.Aggregate.Direct
open NativeProof
set_option autoImplicit false
set_option maxHeartbeats 5000000

def axis (j : Nat) : Row := fun i => if i = j then 1 else 0

def row (c : Int) (pos neg : Nat) : Row :=
  fun i => if i = 0 then c else axis pos i + (-1) * axis neg i

def get (xs : List Int) (i : Nat) := if i = 0 then 0 else xs[i-1]?.getD 0

theorem coordinate (j k : Nat) (xs : List Int) :
    dot (axis j) k xs = if k ≤ j then xs[j-k]?.getD 0 else 0 := by
  induction xs generalizing k with
  | nil => simp [dot]
  | cons x xs ih =>
    rw [dot,ih]
    by_cases eq : k = j
    · subst j
      simp [axis,show ¬ k+1 ≤ k by omega]
    by_cases lt : k < j
    · rw [if_pos (by omega : k+1 ≤ j),if_pos (by omega : k ≤ j)]
      rw [show j-k = j-(k+1)+1 by omega]
      simp [axis,eq]
    · simp [axis,eq,show ¬ k+1 ≤ j by omega,show ¬ k ≤ j by omega]

theorem score (c : Int) (pos neg : Nat) (xs : List Int) :
    value (row c pos neg) xs = c + get xs pos - get xs neg := by
  have changeAt (k : Nat) (positive : 1 ≤ k) :
      dot (row c pos neg) k xs =
        dot (fun i => axis pos i + (-1)*axis neg i) k xs := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih =>
      simp only [dot,row,if_neg (by omega : k ≠ 0)]
      exact congrArg (_ + ·) (ih _ (by omega))
  unfold value
  rw [changeAt 1 (by omega),dot_add,dot_mul,coordinate,coordinate]
  simp only [row,if_pos,get,Int.neg_mul,Int.one_mul]
  repeat' first | split | omega

def width (prior : List Nat) := 2*prior.length+1
def lengthColumn (i : Nat) := 2*i+1

def history (p : Nat × Nat) : List Row :=
  let x := lengthColumn p.2
  let t := x+1
  let y := x+2
  [row p.1 0 t,row (-(p.1 : Int)) t 0,row (2^64-1) 0 t,row 0 t 0,
   row (-1) x t,row 0 x y,row 0 y x]

def lengths (prior : List Nat) :=
  (List.range prior.length).reverse.map lengthColumn ++ [width prior]

def matrix (prior : List Nat) (index : Nat) : List Row :=
  row index 0 (width prior) ::
    ((lengths prior).map (fun i => row 0 i 0) ++ prior.zipIdx.flatMap history)

/-- The numeric consequences needed from actual source hypotheses. -/
structure Consistent (prior : List Nat) (xs : List Int) : Prop where
  size : xs.length = width prior
  nonnegative : ∀ j ∈ lengths prior, 0 ≤ get xs j
  writes : ∀ p ∈ prior.zipIdx,
    let x := lengthColumn p.2
    get xs (x+1) = p.1 ∧ get xs (x+1) ≤ 2^64-1 ∧
    get xs (x+1) < get xs x ∧ get xs (x+2) = get xs x

theorem contradictionRows {prior : List Nat} {index : Nat} {xs : List Int}
    (ok : Consistent prior xs) (bad : get xs (width prior) ≤ index) :
    Passes xs (matrix prior index) := by
  have zero : get xs 0 = 0 := rfl
  intro r mem
  rcases List.mem_cons.mp mem with rfl | more
  · rw [score,zero]; omega
  rcases List.mem_append.mp more with left | right
  · obtain ⟨j,seen,rfl⟩ := List.mem_map.mp left
    rw [score,zero]
    have := ok.nonnegative j seen
    omega
  · obtain ⟨p,seen,part⟩ := List.mem_flatMap.mp right
    obtain ⟨eq,high,low,same⟩ := ok.writes p seen
    simp only [history,List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [score] <;> omega

theorem establishes {prior : List Nat} {index : Nat}
    (no : ∀ xs : List Int, xs.length = width prior →
      TranslateRoots.Refutes xs [matrix prior index]) :
    ∀ xs, Consistent prior xs → index < get xs (width prior) := by
  intro xs ok
  exact Int.lt_of_not_ge fun bad => no _ ok.size _ List.mem_cons_self (contradictionRows ok bad)

#print axioms establishes
end Makoto.S1.Aggregate.Direct
