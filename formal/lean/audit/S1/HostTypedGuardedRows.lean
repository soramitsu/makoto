import HostTypedSymbolicBounds

/-! Rows are affine forms asserted nonnegative. We translate strict
    integer inequalities with a unit offset. The implication checker
    may use up to two hypotheses, with additional constant slack. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


abbrev Rows := List Form

def Holds (xs : List Int) (rs : Rows) := ∀ f ∈ rs, 0 ≤ Form.run xs f

def below (a b : Form) : Form := (b.sub a).sub (Form.constant 1)

def relation (op : Op) (a b : Form) : Option Rows :=
  match op with
  | .le => some [b.sub a]
  | .lt => some [below a b]
  | .ge => some [a.sub b]
  | .gt => some [below b a]
  | .eq => some [b.sub a,a.sub b]
  | _ => none

def tautology (a : Form) := decide (0 ≤ a.bias) && a.weights.all (· == 0)

def enough (rs : Rows) (f : Form) :=
  tautology f || rs.any fun a =>
    tautology (f.sub a) || rs.any (fun b => tautology ((f.sub a).sub b))

def implies (rs : Rows) (goals : Rows) := goals.all (enough rs)

variable {rs ts : Rows} {xs : List Int} {a b : Form} {op : Op} {s : SpecBinOp}

theorem append : Holds xs (rs ++ ts) ↔ Holds xs rs ∧ Holds xs ts := by
  simp [Holds,List.mem_append,or_imp,forall_and]

theorem empty : Holds xs [] := by simp [Holds]

theorem constant (ok : tautology a = true) (xs : List Int) : 0 ≤ Form.run xs a := by
  obtain ⟨bias,z⟩ := Bool.and_eq_true_iff.mp ok
  rw [Form.run,Form.zeroDot z,Int.add_zero]
  exact of_decide_eq_true bias

theorem nonnegative (facts : Holds xs rs) (ok : enough rs a = true) : 0 ≤ Form.run xs a := by
  rcases Bool.or_eq_true_iff.mp ok with truth | useRow
  · exact constant truth _
  obtain ⟨f,inside,hit⟩ := List.any_eq_true.mp useRow
  have pos := facts f inside
  rcases Bool.or_eq_true_iff.mp hit with one | pair
  · have := constant one xs
    rw [Form.runSub] at this
    omega
  obtain ⟨g,mem,two⟩ := List.any_eq_true.mp pair
  have pos' := facts g mem
  have := constant two xs
  rw [Form.runSub,Form.runSub] at this
  omega

theorem implied (facts : Holds xs rs) (ok : implies rs ts = true) : Holds xs ts :=
  fun f mem => nonnegative facts (List.all_eq_true.mp ok f mem)

theorem predicate (ok : relation (intOp s) a b = some rs) (xs : List Int) :
    (meanBinary s false (.int (Form.run xs a)) (.int (Form.run xs b))).yes ↔ Holds xs rs := by
  cases s <;> simp only [intOp,relation,Option.some.injEq] at ok <;> try contradiction
  all_goals
    subst rs
    simp [meanBinary,judgedYes,Goal.compared,intOp,Holds,below,Image.int,Image.num]
    <;> omega

theorem proposition [Meaning] {p : Schema.Program} {ρ : Valuation} {l r : Term}
    (left : l.val p ρ = .int (Form.run xs a)) (right : r.val p ρ = .int (Form.run xs b))
    (ok : relation op a b = some rs) :
    (Term.bin op l r).holds p ρ ↔ Holds xs rs := by
  cases op <;> simp only [relation,Option.some.injEq] at ok <;> try contradiction
  all_goals
    subst rs
    simp [left,right,Holds,below,Image.int,Image.num]
    <;> omega

#print axioms append
#print axioms implied
#print axioms predicate
#print axioms proposition
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded
