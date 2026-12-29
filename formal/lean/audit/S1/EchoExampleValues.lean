import DataExampleTranscript

/-! Evaluate closed data subterms and integer comparisons in an example.
    Bound variables are supplied only while checking a bounded quantifier.
    Reject unsupported operations before interpreting a negative example. -/
namespace Makoto.S1.Raw.Full.Goal.ExampleGoals.Closed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev Inputs := Nat → Option Int

def Knows (σ : Inputs) (ρ : Valuation) : Prop :=
  ∀ i n, σ i = some n → ρ (.bound i) = .int n

def value (p : Program) (σ : Inputs) : Term → Option Image
  | .var (.bound i) => (σ i).map Image.int
  | .int n => some (.int n)
  | .node _ l args => do return .node l (← value p σ args).children
  | .nil => some (.node .list [])
  | .cons a b => do return .node .list ((← value p σ a) :: (← value p σ b).children)
  | .field _ i a => do return ((← value p σ a).children[i]?).getD .unit
  | .len a => do return .int (← value p σ a).children.length
  | .get ty a i => do return nth (Goal.default p ty) (← value p σ a).children (← value p σ i).num
  | .bin op a b => do return .int (numeric op (← value p σ a).num (← value p σ b).num)
  | .ite (.bin .le x y) a b => do
    let m ← value p σ x
    let n ← value p σ y
    let left ← value p σ a
    let right ← value p σ b
    return if m.num ≤ n.num then left else right
  | _ => none

variable {p : Program} {σ : Inputs} {ρ : Valuation} {a b t : Term} {x : Image} {r : Bool}

theorem exactValue [Meaning] (given : Knows σ ρ) (ok : value p σ t = some x) : t.val p ρ = x := by
  induction t using value.induct generalizing x with
  | case1 i =>
    obtain ⟨n,eq,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact given i n eq
  | case2 | case4 => cases ok; rfl
  | case3 _ _ _ ih | case6 _ _ _ ih | case7 _ ih =>
    simp only [value,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨v,h,rfl⟩ := ok
    simp only [Term.valNode,Term.valField,Term.valLen,ih h]
  | case5 _ _ ih jh | case8 _ _ _ ih jh | case9 _ _ _ ih jh =>
    simp only [value,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨v,h,w,k,rfl⟩ := ok
    simp only [Term.valCons,Term.valGet,Term.valBin,ih h,jh k]
  | case10 _ _ _ _ a b c d =>
    simp only [value,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,h,_,j,_,k,_,l,rfl⟩ := ok
    rw [Term.valIte,Term.holdsLe,a h,b j,c k,d l]
    split <;> rfl
  | case11 => unfold value at ok; split at ok <;> grind

def comparison (op : Op) (x y : Int) : Option Bool :=
  match op with
  | .eq => some (decide (x = y))
  | .ne => some (decide (x ≠ y))
  | .lt => some (decide (x < y))
  | .le => some (decide (x ≤ y))
  | .gt => some (decide (x > y))
  | .ge => some (decide (x ≥ y))
  | _ => none

def numerical (p : Program) (σ : Inputs) (op : Op) (a b : Term) : Option Bool := do
  let .node (.int x) [] ← value p σ a | none
  let .node (.int y) [] ← value p σ b | none
  comparison op x y

theorem exactComparison [Meaning] {op : Op} (given : Knows σ ρ)
    (ok : numerical p σ op a b = some r) : (Term.bin op a b).holds p ρ ↔ r = true := by
  simp only [numerical,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,left,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨_,right,ok⟩ := ok
  split at ok <;> try contradiction
  cases op <;> simp only [comparison,Option.some.injEq,reduceCtorEq] at ok <;> try contradiction
  all_goals rw [← ok]; simp [exactValue given left,exactValue given right]

def test (p : Program) (σ : Inputs) : Term → Option Bool
  | .prop b => some b
  | .not a => do return !(← test p σ a)
  | .bin .and a b => do return (← test p σ a) && (← test p σ b)
  | .bin .or a b => do return (← test p σ a) || (← test p σ b)
  | .bin .imp a b => do return !(← test p σ a) || (← test p σ b)
  | .bin op a b => numerical p σ op a b
  | _ => none

theorem exactTest [Meaning] (given : Knows σ ρ) (ok : test p σ t = some r) : t.holds p ρ ↔ r = true := by
  induction t using test.induct generalizing r with
  | case1 => cases ok; exact Iff.rfl
  | case2 _ ih =>
    simp only [test,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨v,h,rfl⟩ := ok
    simp [ih h]
  | case3 _ _ ih jh | case4 _ _ ih jh | case5 _ _ ih jh =>
    simp only [test,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨v,h,w,k,rfl⟩ := ok
    simp [ih h,jh k] <;> (cases v <;> simp)
  | case6 => rw [test] at ok <;> first | exact exactComparison given ok | assumption
  | case7 => unfold test at ok; split at ok <;> grind

def empty : Inputs := fun _ => none

theorem knowsEmpty (ρ : Valuation) : Knows empty ρ :=
  fun _ _ h => nomatch h

def assign (k i : Nat) : Inputs := fun x => if x = k then some i else none

theorem knowsBound (ρ : Valuation) (k i : Nat) :
    Knows (assign k i) (ρ.with (.bound k) (.int i)) := by
  intro x v h
  simp only [assign] at h
  split at h <;> try contradiction
  cases h
  subst x
  simp [Valuation.with]

#print axioms exactTest
end Makoto.S1.Raw.Full.Goal.ExampleGoals.Closed
