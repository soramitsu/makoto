import DataErasedShapes

/-! A mathematical decimal width with a proof of the recursive
    equation on the specification function in the input program. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Decimal
open Schema Interleaved.Table.Shapes
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def limit : Int := 3402823669209384634633746074317682114

def width (n : Int) : Int := if n < 10 then 1 else width (n/10) + 1
termination_by n.toNat
decreasing_by omega

theorem small {n : Int} (low : n < 10) : width n = 1 := by rw [width,if_pos low]

theorem step {n : Int} (high : 10 ≤ n) : width n = width (n/10)+1 := by
  rw [width,if_neg (by omega)]

theorem positive (n : Int) : 1 ≤ width n := by
  by_cases low : n < 10
  · rw [small low]
    exact Int.le_refl _
  · rw [step (by omega)]
    have := positive (n/10)
    omega
termination_by n.toNat
decreasing_by omega

theorem bound (k : Nat) (n : Int) (pos : 0 < k) (size : n < (10:Int)^k) :
    width n ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases low : n < 10
    · rw [small low]
      omega
    · rw [step (by omega)]
      rw [Int.pow_succ] at size
      have more : 0 < k := by
        cases k with
        | zero => simp at size; omega
        | succ k => omega
      have := ih (n/10) more (by omega)
      omega

theorem exactBound (k : Nat) (n : Int) (pos : 0 < k) :
    width n ≤ k ↔ n < (10:Int)^k := by
  refine ⟨?_,bound k n pos⟩
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    intro fits
    by_cases low : n < 10
    · have size : 0 < (10:Int)^k := Int.pow_pos (by decide)
      rw [Int.pow_succ]
      omega
    · rw [step (n := n) (by omega)] at fits
      have enough := positive (n/10)
      have := ih (n/10) (by omega) (by omega)
      rw [Int.pow_succ]
      omega

theorem boundedWidth {n : Int} (ok : n ≤ limit) : width n ≤ 37 :=
  bound 37 n (by decide) (Int.lt_of_le_of_lt ok (by decide))

abbrev decimal : Meaning where
  value
    | 8,[n] => .int (width n.num)
    | _,_ => .unit
  truth _ _ := False

attribute [local instance] decimal

def sizeOf (t : Term) : Term := .app 8 (.cons t .nil)

theorem sizeValue (p : Program) (ρ : Valuation) (t : Term) :
    (sizeOf t).val p ρ = .int (width (t.val p ρ).num) := rfl

private def input := Term.var (.free 0 .MathInt)
private def vars : Env := ⟨[some input],[some input],none,[]⟩

def body : Term :=
  .ite (.bin .lt input (.int 10)) (.int 1)
    (.bin .add (sizeOf (.bin .div input (.int 10))) (.int 1))

def checks (p : Program) : Bool :=
  p.specFns[8]?.any fun g =>
    decide (g.params = [0] ∧ g.ret = .MathInt ∧ g.requires = [] ∧ g.recursive = true ∧
      render p vars false g.body = some body)

variable {p : Program}

private theorem shown {g : SpecFn} (param : g.params = [0]) (x : Image) :
    Shows p (fun _ => x) vars (.given g [x]) := by
  constructor
  · intro l term slot
    cases l <;> simp [vars] at slot
    subst term
    simp [input,View.given,param]
  · intro l term slot
    cases l <;> simp [vars] at slot
    subst term
    simp [input,View.given,param]
  · simp [vars]
  · simp [vars]

def Equation (p : Program) : Prop :=
  ∃ g, p.specFns[8]? = some g ∧ g.params = [0] ∧ g.ret = .MathInt ∧ g.requires = [] ∧
    g.recursive = true ∧ ∀ x,
      Meaning.value 8 [x] = mean p (.given g [x]) g.body ∧
      (Meaning.truth 8 [x] ↔ (mean p (.given g [x]) g.body).yes)

theorem equation (ok : checks p = true) : Equation p := by
  obtain ⟨g,idx,checked⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨param,ret,req,rec',result⟩ := of_decide_eq_true checked
  refine ⟨g,idx,param,ret,req,rec',fun x => ?_⟩
  have actual : body.val p (fun _ => x) = mean p (.given g [x]) g.body :=
    renders g.body (shown param x) result
  have e : body.val p (fun _ => x) = Image.int (width x.num) := by
    simp [body,input,Term.valIte,numeric,sizeValue]
    by_cases low : x.num < 10
    · rw [if_pos low,small low]
    · rw [if_neg low,step (n := x.num) (by omega)]
  rw [← actual,e]
  exact ⟨rfl,by change False ↔ _; simp [Image.int,Image.yes]⟩

#print axioms positive
#print axioms exactBound
#print axioms boundedWidth
#print axioms equation
end Makoto.S1.Raw.Full.Goal.Erased.Decimal
