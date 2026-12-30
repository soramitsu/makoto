import DataCompoundSemantics

/-! Compute arithmetic and Boolean operators with the same images
    as the denotational specification semantics. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def truth : Image → Bool
  | .node (.bool true) [] => true
  | _ => false

theorem trueExactly {d : Image} : truth d = true ↔ d.yes := by
  cases d with
  | node l ds =>
    cases l <;> cases ds <;> simp [truth,Image.yes,Image.bool]
    split <;> simp_all

theorem reify (d : Image) : Image.bool (truth d) = judged d.yes := by
  by_cases h : d.yes
  · simp [judged,h,trueExactly.mpr h]
  · have no : truth d = false := Bool.eq_false_iff.mpr (fun t => h (trueExactly.mp t))
    simp [judged,h,no]

def compare (op : SpecBinOp) (x y : Image) : Option Image :=
  match op with
  | .Add | .Sub | .Mul | .Div | .Mod => some (.int (numeric (intOp op) x.num y.num))
  | .Lt => some (.bool (decide (x.num < y.num)))
  | .Le => some (.bool (decide (x.num ≤ y.num)))
  | .Gt => some (.bool (decide (x.num > y.num)))
  | .Ge => some (.bool (decide (x.num ≥ y.num)))
  | .And => some (.bool (truth x && truth y))
  | .Or => some (.bool (truth x || truth y))
  | .Implies => some (.bool (!truth x || truth y))
  | .Iff => some (.bool (truth x == truth y))
  | .Eq | .Ne => none

theorem bin {op : SpecBinOp} {x y z : Image} (h : compare op x y = some z) (q : Bool) :
    z = meanBinary op q x y := by
  cases op <;> simp only [compare,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst z
  all_goals try rfl
  all_goals simp only [meanBinary,judged,intOp,compared]
  all_goals try rfl
  all_goals
    have lhs := @trueExactly x
    have rhs := @trueExactly y
    cases a : truth x <;> cases b : truth y <;> simp_all

#print axioms trueExactly
#print axioms reify
#print axioms bin
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
