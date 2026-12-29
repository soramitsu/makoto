import DataErasedDecimalRows

/-! Source contract interpretation for the single argument, and
    extraction of the machine result from the returned postcondition. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Decimal
open Schema Interleaved.Table.Shapes
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

attribute [local instance] decimal

def args (n : Int) := [number n .U128]
private def firstTerm := Term.var (.free 0 .MathInt)
private def resultTerm := Term.var (.free 1 .MathInt)
private def roles : Env := ⟨[some firstTerm],[],some resultTerm,[]⟩
private def vals (v : View) : Valuation
  | .free 0 _ => v.cur 0
  | _ => v.result

def assumed (p : Program) (c : Clause) :=
  decide (render p roles true c.prop = some (enough firstTerm))

def promised (p : Program) (c : Clause) :=
  decide (render p roles true c.prop = some (answer firstTerm resultTerm))

def matchesEntry (p : Program) (f : Func) : Bool :=
  decide (f.params.length = 1 ∧ f.ret = .Int .Usize ∧ f.mayDiverge = false ∧
    exclusive f 0 = false) &&
  (f.locals.all fun d => Goal.stored d.ty) &&
  (f.locals[0]?).any (fun d => decide (d.ty = .Int .U128)) &&
  f.requires.any (assumed p) && f.requires.all (assumed p) && f.ensures.any (promised p)

variable {p : Program} {f : Func} {i n : Nat} {b : Budget} {x : Int} {out : Full.Good}

private theorem linked (v : View) : Shows p (vals v) roles v := by
  constructor
  · intro l t here
    cases l <;> simp [roles] at here
    subst t
    rfl
  · simp [roles]
  · intro t here
    cases here
    rfl
  · simp [roles]

theorem given (x : Int) : inputs (args x) 0 = Image.int x := by
  have yes : Sees (.int x) (number x .U128) := Goal.scalar rfl
  exact (seesImage yes (liveScalar (by simp))).symm

theorem pre (ok : f.requires.all (assumed p) = true)
    (plain : f.locals.all (fun d => Goal.stored d.ty) = true)
    (small : x ≤ limit) : Requires p f (args x) := by
  refine ⟨Within.flat plain,fun c mem => ?_⟩
  have seen := of_decide_eq_true (List.all_eq_true.mp ok _ mem)
  let v : View := ⟨inputs (args x),inputs (args x),.unit,fun _ => .unit⟩
  have req : (enough firstTerm).holds p (vals v) ↔ (mean p v c.prop).yes :=
    renders c.prop (linked v) seen
  apply req.mp
  change (inputs (args x) 0).num ≤ limit
  rw [given,Image.numInt]
  exact small

theorem result (index : p.fns[i]? = some f) (ret : f.ret = .Int .Usize)
    (stable : exclusive f 0 = false) (ok : f.ensures.any (promised p) = true)
    (post : Promises p f (args x) out.memory out.value)
    (sound : Ensures p i (args x) b n out) : out.value = number (width x) .Usize := by
  obtain ⟨c,mem,yes⟩ := List.any_eq_true.mp ok
  let v : View :=
    ⟨finals f (inputs (args x)) out.memory,inputs (args x),image out.value,fun _ => .unit⟩
  have claim : (answer firstTerm resultTerm).holds p (vals v) ↔ (mean p v c.prop).yes :=
    renders c.prop (linked v) (of_decide_eq_true yes)
  have held := claim.mpr (post _ mem)
  have eq : image out.value = .int (width (v.cur 0).num) := held.1.1
  have same : v.cur 0 = .int x := by
    change finals f (inputs (args x)) out.memory 0 = _
    rw [finals,if_neg (by simp [stable]),given]
  rw [same,Image.numInt] at eq
  obtain ⟨g,_,_,begins,_,_,_,_,_,fit,_⟩ := sound
  have name := begins.2.1
  rw [index] at name
  cases name
  rw [ret] at fit
  have fit := Static.fitsHas fit
  generalize e : out.value = r at eq fit ⊢
  cases fit <;> try contradiction
  rename_i y _
  have yes : Sees (.int y) (number y .Usize) := Goal.scalar rfl
  change image (number y .Usize) = .int (width x) at eq
  rw [← seesImage yes (liveScalar (by simp)),intEq] at eq
  exact congrArg (number · .Usize) eq

#print axioms pre
#print axioms result
end Makoto.S1.Raw.Full.Goal.Erased.Decimal
