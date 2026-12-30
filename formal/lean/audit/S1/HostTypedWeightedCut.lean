import HostTypedGuardedRows

/-! A certificate specifies nonnegative multipliers for every
    premise, followed by a positive divisor. The variable coefficients
    must divide exactly. Only the constant term is rounded down. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


structure Cut where
  weights : List Int
  divisor : Int
  deriving DecidableEq

def divide (a : Form) (k : Int) : Form := ⟨a.bias / k,a.weights.map (· / k)⟩

def checked (rs : Rows) (c : Cut) : Option Form := do
  guard (c.weights.length = rs.length ∧ 0 < c.divisor)
  guard (c.weights.all (fun x => decide (0 ≤ x)) && c.weights.any (fun x => decide (0 < x)))
  let a := Form.combination c.weights rs
  guard (a.weights.all fun x => decide (x % c.divisor = 0))
  return divide a c.divisor

variable {xs ws : List Int} {rs : Rows} {k : Int} {a : Form} {c : Cut}

theorem weighted (facts : Holds xs rs) (ok : ws.all (fun x => decide (0 ≤ x)) = true) :
    0 ≤ Form.run xs (Form.combination ws rs) := by
  induction ws generalizing rs with
  | nil => cases rs <;> simp [Form.combination]
  | cons w tail ih =>
    cases rs with
    | nil => simp [Form.combination]
    | cons r rest =>
      obtain ⟨pos,next⟩ := Bool.and_eq_true_iff.mp ok
      rw [Form.combination,Form.runAdd,Form.runScale]
      exact Int.add_nonneg (Int.mul_nonneg (of_decide_eq_true pos) (facts r List.mem_cons_self))
        (ih (fun f mem => facts _ (List.mem_cons_of_mem _ mem)) next)

theorem rescale (ok : ws.all (fun x => decide (x % k = 0)) = true) :
    (ws.map (· / k)).map (k * ·) = ws := by
  induction ws with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨z,next⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.map_cons,List.map_cons,Int.mul_ediv_cancel_of_emod_eq_zero (of_decide_eq_true z),ih next]

theorem remainder (xs : List Int) (ok : a.weights.all (fun x => decide (x % k = 0)) = true) :
    Form.run xs a = k * Form.run xs (divide a k) + a.bias % k := by
  simp only [Form.run,divide,Int.mul_add,← Form.scaleDot,rescale ok]
  have eq := Int.emod_add_ediv_mul a.bias k
  rw [Int.mul_comm (a.bias / k)] at eq
  omega

theorem integral (bound : 0 ≤ Form.run xs a) (pos : 0 < k)
    (ok : a.weights.all (fun x => decide (x % k = 0)) = true) :
    0 ≤ Form.run xs (divide a k) := by
  apply Int.le_of_not_gt
  intro neg
  have small := Int.mul_le_mul_of_nonneg_left
    (show Form.run xs (divide a k) ≤ -1 by omega) (Int.le_of_lt pos)
  rw [Int.mul_neg_one] at small
  have rem := Int.emod_lt_of_pos a.bias pos
  rw [remainder xs ok] at bound
  omega

theorem valid (facts : Holds xs rs) (hit : checked rs c = some a) : 0 ≤ Form.run xs a := by
  simp only [checked,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true] at hit
  obtain ⟨_,⟨_,pos⟩,_,⟨nonneg,_⟩,_,exactWeights,rfl⟩ := hit
  exact integral (weighted facts nonneg) pos exactWeights

theorem dimensions (hit : checked rs c = some a) :
    c.weights.length = rs.length ∧ 0 < c.divisor ∧
    (∀ x ∈ c.weights, 0 ≤ x) ∧ ∃ x ∈ c.weights, 0 < x := by
  simp only [checked,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at hit
  obtain ⟨_,⟨len,pos⟩,_,checks,_⟩ := hit
  exact ⟨len,pos,checks⟩

#print axioms weighted
#print axioms rescale
#print axioms remainder
#print axioms integral
#print axioms valid
#print axioms dimensions
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted
