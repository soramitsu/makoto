import DataGoalMeaning

/-! Partial evaluation of numeric operations. The proof below covers
    the original equations, including their exact division convention.
    Neither malformed integer literals nor arithmetic with a zero divisor
    receive a value in this checker. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def integer : Image → Option Int
  | .node (.int n) [] => some n
  | _ => none

def compute (op : Op) (x y : Int) : Option Int :=
  match op with
  | .add | .sub | .mul => some (numeric op x y)
  | .div | .mod | .tdiv | .tmod => if y = 0 then none else some (numeric op x y)
  | _ => none

def compareInt (op : Op) (x y : Int) : Option Bool :=
  match op with
  | .eq => some (decide (x = y))
  | .ne => some (decide (x ≠ y))
  | .lt => some (decide (x < y))
  | .le => some (decide (x ≤ y))
  | .gt => some (decide (x > y))
  | .ge => some (decide (x ≥ y))
  | _ => none

variable {op : Op} {a b : Term} {x y z : Int} {s : SpecBinOp} {bit : Bool}

theorem obtained {v : Image} (ok : integer v = some z) : v = .int z := by
  unfold integer at ok
  split at ok <;> simp_all [Image.int]

theorem computed (ok : compute op x y = some z) : numeric op x y = z := by
  unfold compute at ok
  split at ok <;> try contradiction
  all_goals try split at ok <;> try contradiction
  all_goals exact Option.some.inj ok

theorem arithmetic (ok : compute (intOp s) x y = some z) (q : Bool) :
    meanBinary s q (.int x) (.int y) = .int z := by
  rw [← computed ok]
  cases s <;> first | rfl | contradiction

theorem tested (ok : compareInt (intOp s) x y = some bit) :
    (meanBinary s false (.int x) (.int y)).yes ↔ bit = true := by
  cases s <;> simp only [intOp,compareInt,Option.some.injEq] at ok <;> try contradiction
  all_goals subst bit; simp [meanBinary,intOp,compared,judgedYes,Image.int,Image.num]

theorem comparedInt [Meaning] {p : Schema.Program} {ρ : Valuation}
    (left : a.val p ρ = .int x) (right : b.val p ρ = .int y)
    (ok : compareInt op x y = some bit) :
    (Term.bin op a b).holds p ρ ↔ bit = true := by
  cases op <;> simp only [compareInt,Option.some.injEq] at ok <;> try contradiction
  all_goals subst bit; simp [left,right,Image.int,Image.num]

#print axioms obtained
#print axioms computed
#print axioms arithmetic
#print axioms tested
#print axioms comparedInt
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver
