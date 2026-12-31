import DataArithmeticFacts

/-! A numeric distinction proves unequal data values. Numeric equality
    alone never establishes equality of the underlying data. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def ordered (es : Edges) (n : Nat) (a b : Term) (k : Int) :=
  path es n a b k || splitOrder es n a b k

def formula (es : Edges) (n : Nat) : Term → Bool
  | .bin .le a b | .bin .ge b a => ordered es n a b 0
  | .bin .lt a b | .bin .gt b a => ordered es n a b (-1)
  | .bin .ne a b | .not (.bin .eq a b) =>
    ordered es n a b (-1) || ordered es n b a (-1)
  | .bin .eq a b => decide (a = b)
  | .bin .and a b => formula es n a && formula es n b
  | .bin .or a b => formula es n a || formula es n b
  | .bin .imp _ b => formula es n b
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {t x y : Term} {es : Edges}
    {n : Nat} {k : Int}

theorem orderTrue (known : Ordered p ρ es) (ok : ordered es n x y k = true) :
    (x.val p ρ).num ≤ (y.val p ρ).num + k :=
  (Bool.or_eq_true_iff.mp ok).elim (along known) (orderedSplit known)

theorem different (known : Ordered p ρ es)
    (ok : (ordered es n x y (-1) || ordered es n y x (-1)) = true) :
    x.val p ρ ≠ y.val p ρ := by
  intro eq
  rcases Bool.or_eq_true_iff.mp ok with a | b
  · have less := orderTrue known a
    rw [eq] at less
    omega
  have less := orderTrue known b
  rw [eq] at less
  omega

theorem holds (known : Ordered p ρ es) (ok : formula es n t = true) : t.holds p ρ := by
  fun_induction formula es n t
  case case1 | case2 | case3 | case4 =>
    have le := orderTrue known ok
    simp only [Term.holdsLe,Term.holdsGe,Term.holdsLt,Term.holdsGt]
    omega
  case case5 | case6 => exact different known ok
  case case7 => simp only [Term.holdsEq,of_decide_eq_true ok]
  case case8 lhs rhs =>
    rw [Bool.and_eq_true] at ok
    exact ⟨lhs ok.1,rhs ok.2⟩
  case case9 lhs rhs => exact Or.imp lhs rhs (Bool.or_eq_true_iff.mp ok)
  case case10 ih => exact fun _ => ih ok
  all_goals contradiction

#print axioms orderTrue
#print axioms different
#print axioms holds
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
