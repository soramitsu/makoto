import audit.NativeProof.FieldSlice
import audit.NativeProof.DirectAffineGoal

/-!
The two actual direct translations have five scalar columns, a common
twenty-row prefix and two distinct counterexample branches. Reconstruct
the premise rows independently and establish coverage without using the
specific endpoint equations to solve either counterexample. -/
namespace NativeProof.FieldSlice.Bounds
open TranslateRoots

def left : Path := ⟨0,"f_left",["f_bytes"]⟩
def right : Path := ⟨0,"f_right",["f_bytes"]⟩

def window (second : Bool) : Window :=
  if second then ⟨right,4,5⟩ else ⟨left,1,2⟩

/-- The two ignored children per row of H1 are a quantified byte
invariant and the flag bounds. They never contribute a length. -/
def hypotheses : List Hyp := [
  .both (.both (.both (.length left 6) .skip) .skip)
        (.both (.both (.length right 6) .skip) .skip),
  .fixed 1 0, .bounded 1, .fixed 2 2, .bounded 2, .ordered 1 2, .capped 2 left false,
  .fixed 3 2, .bounded 3, .capped 3 left true,
  .fixed 4 0, .bounded 4, .fixed 5 2, .bounded 5, .ordered 4 5, .capped 5 right false]

def visits : Nat := 2^18

theorem selected (second : Bool) :
    seek (window second).path visits hypotheses = some 6 := by cases second <;> rfl

def r (k a b c d e : Int) : Row
  | 0 => k
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | _ => 0

def cols (v : Values) := [v.binder 1,v.binder 2,v.binder 3,v.binder 4,v.binder 5]

private theorem evaluate (k a b c d e : Int) (v : Values) :
    value (r k a b c d e) (cols v) = k +
      (a * v.binder 1 + (b * v.binder 2 + (c * v.binder 3 +
      (d * v.binder 4 + (e * v.binder 5 + 0))))) := rfl

/-- Rows appear in the order emitted after pruning repeated inequalities.
Columns 1..5 correspond to t0_0 through t4_0. -/
def common : List Row := [
  r 0 (-1) 0 0 0 0, r 0 1 0 0 0 0, r 18446744073709551615 (-1) 0 0 0 0,
  r 2 0 (-1) 0 0 0, r (-2) 0 1 0 0 0, r 18446744073709551615 0 (-1) 0 0 0,
  r 0 0 1 0 0 0, r 0 (-1) 1 0 0 0,
  r 2 0 0 (-1) 0 0, r (-2) 0 0 1 0 0, r 18446744073709551615 0 0 (-1) 0 0,
  r 0 0 0 1 0 0,
  r 0 0 0 0 (-1) 0, r 0 0 0 0 1 0, r 18446744073709551615 0 0 0 (-1) 0,
  r 2 0 0 0 0 (-1), r (-2) 0 0 0 0 1, r 18446744073709551615 0 0 0 0 (-1),
  r 0 0 0 0 0 1, r 0 0 0 0 (-1) 1]

theorem premiseRows {v : Values} (holds : Holds v hypotheses) : Passes (cols v) common := by
  obtain ⟨_,h2,h3,h4,h5,h6,_,h8,h9,_,h11,h12,h13,h14,h15,_⟩ := holds
  simp only [Hyp.holds] at h2 h3 h4 h5 h6 h8 h9 h11 h12 h13 h14 h15
  simp [Passes,common,evaluate]
  repeat' first | constructor | omega

theorem lower {v : Values} (second : Bool) (holds : Holds v hypotheses) :
    0 ≤ v.binder (window second).lo := by
  obtain ⟨_,_,h3,_,_,_,_,_,_,_,_,h12,_⟩ := holds
  cases second
  · exact h3.1
  · exact h12.1

def emptyRow (second : Bool) : Row :=
  if second then r 0 0 0 0 1 (-1) else r 0 1 (-1) 0 0 0

def longRow (second : Bool) (n : Int) : Row :=
  if second then r (-n-1) 0 0 0 0 1 else r (-n-1) 0 1 0 0 0

def branches (second : Bool) (n : Int) : Branches :=
  [common ++ [emptyRow second],common ++ [longRow second n]]

theorem emptyPass (v : Values) (second : Bool)
    (empty : v.binder (window second).hi ≤ v.binder (window second).lo) :
    0 ≤ value (emptyRow second) (cols v) := by
  cases second <;> simp [window,emptyRow,evaluate] at * <;> omega

theorem longPass (v : Values) (second : Bool) (n : Int)
    (long : n < v.binder (window second).hi) :
    0 ≤ value (longRow second n) (cols v) := by
  cases second <;> simp [window,longRow,evaluate] at * <;> omega

private theorem extend {v : Values} (pass : Passes (cols v) common) {row : Row}
    (last : 0 ≤ value row (cols v)) : Passes (cols v) (common ++ [row]) := by
  intro t member
  rcases List.mem_append.mp member with first | rest
  · exact pass t first
  · cases List.mem_singleton.mp rest
    exact last

/-- No endpoint equations or concrete length assumptions are needed
here. The first inequality is already a premise, so the other two
counterexamples exhaust failures of the strengthened claim. -/
theorem fromRefutation (v : Values) (second : Bool) (n : Int)
    (pass : Passes (cols v) common) (lo : 0 ≤ v.binder (window second).lo)
    (refuted : Refutes (cols v) (branches second n)) :
    production (v.binder (window second).lo) (v.binder (window second).hi) n := by
  refine ⟨lo,Int.lt_of_not_ge ?_,Int.le_of_not_gt ?_⟩
  · intro empty
    exact refuted _ List.mem_cons_self (extend pass (emptyPass v second empty))
  · intro long
    exact refuted _ (List.mem_cons_of_mem _ List.mem_cons_self)
      (extend pass (longPass v second n long))

theorem checked (second : Bool) (n : Int) (kernel : DirectAffineGoal.Kernel)
    (size : seek (window second).path visits hypotheses = some n)
    (accepted : DirectAffineGoal.Accepted kernel 5 (branches second n)) :
    ∀ v, Holds v hypotheses → claim (window second) v := by
  apply strengthen _ size
  intro v holds
  exact fromRefutation v second n (premiseRows holds) (lower second holds)
    (DirectAffineGoal.accepted_refutes kernel _ _ accepted)

theorem controls :
    seek left 3 [.both (.length right 6) .skip] = none ∧
    seek left 1 [.length {left with root := 1} 6] = none ∧
    seek left 1 [.both (.length left 6) .skip] = none ∧
    seek left 3 [.both (.length left 0) (.length left 6)] = some 0 ∧
    seek left 3 [.both (.length left (-1)) (.length left 6)] = some 6 := by decide +kernel

end NativeProof.FieldSlice.Bounds
