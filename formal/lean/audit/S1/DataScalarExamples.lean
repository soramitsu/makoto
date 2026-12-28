import DataExampleGoals
import DataPackage

/-! Decide scalar contract examples after generating all of their questions.
    Both projections matter. A Boolean value differs from a proposition,
    and a rejected subterm must never become a true negated claim. -/
namespace Makoto.S1.Raw.Full.Goal.ExampleGoals.Scalar
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Answer where
  label : Label
  truth : Bool := false

def Answer.value (x : Answer) : Image := .node x.label []

def binary (op : Op) (x y : Answer) : Answer :=
  let a := x.value.num
  let b := y.value.num
  let test := match op with
    | .eq => decide (x.label = y.label)
    | .ne => decide (x.label ≠ y.label)
    | .lt => decide (a < b)
    | .gt => decide (a > b)
    | .le => decide (a ≤ b)
    | .ge => decide (a ≥ b)
    | .and => x.truth && y.truth
    | .or => x.truth || y.truth
    | .imp => !x.truth || y.truth
    | .iff => x.truth == y.truth
    | _ => false
  ⟨.int (numeric op a b),test⟩

def evaluate : Term → Option Answer
  | .int n => some ⟨.int n,false⟩
  | .node .Bool (.bool b) .nil => some ⟨.bool b,false⟩
  | .prop b => some ⟨.unit,b⟩
  | .neg a => do return ⟨.int (-(← evaluate a).value.num),false⟩
  | .not a => do return ⟨.unit,!(← evaluate a).truth⟩
  | .bin op a b => do return binary op (← evaluate a) (← evaluate b)
  | .word op w sg a b => do
    guard (op = .band ∨ op = .bor ∨ op = .bxor)
    return ⟨.int (bitwise op w sg (← evaluate a).value.num (← evaluate b).value.num),false⟩
  | _ => none

variable [Meaning] {p : Program} {ρ : Valuation} {a b : Term} {x y : Answer}

def Agrees (p : Program) (ρ : Valuation) (a : Term) (x : Answer) : Prop :=
  a.val p ρ = x.value ∧ (a.holds p ρ ↔ x.truth = true)

theorem binaryAgrees (op : Op) (left : Agrees p ρ a x) (right : Agrees p ρ b y) :
    Agrees p ρ (.bin op a b) (binary op x y) := by
  obtain ⟨vx,hx⟩ := left
  obtain ⟨vy,hy⟩ := right
  constructor
  · rw [Term.valBin,vx,vy]
    rfl
  · cases op <;> simp [binary,vx,vy,hx,hy,Answer.value] <;>
      first | (change ¬False; exact id) | (cases ex : x.truth <;> cases ey : y.truth <;> decide)

theorem agrees (ok : evaluate a = some x) : Agrees p ρ a x := by
  induction a using evaluate.induct generalizing x with
  | case1 n => simp [evaluate] at ok; subst x; exact ⟨rfl,by simp [Term.holds,Term.sem]⟩
  | case2 b => simp [evaluate] at ok; subst x; exact ⟨rfl,by simp [Term.holds,Term.sem]⟩
  | case3 b => simp [evaluate] at ok; subst x; exact ⟨rfl,by simp [Term.holds,Term.sem]⟩
  | case4 a ih =>
    simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨v,h,rfl⟩ := ok
    exact ⟨by rw [Term.valNeg,(ih h).1]; rfl,by simp [Term.holds,Term.sem]⟩
  | case5 a ih =>
    simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨v,h,rfl⟩ := ok
    exact ⟨rfl,by simp [Term.holdsNot,(ih h).2]⟩
  | case6 op a b left right =>
    simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨v,h,w,k,rfl⟩ := ok
    exact binaryAgrees op (left h) (right k)
  | case7 op w sg a b left right =>
    simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,v,h,u,k,rfl⟩ := ok
    exact ⟨by rw [Term.valWord,(left h).1,(right k).1]; rfl,by simp [Term.holds,Term.sem]⟩
  | case8 => unfold evaluate at ok; split at ok <;> grind

def check (p : Program) (e : Schema.Example) : Bool :=
  (questions p e).any fun qs => qs.all fun t => (evaluate t).any Answer.truth

def Verified (p : Program) : Prop :=
  ∀ e ∈ p.examples, ∃ q, plan p e = some q ∧ ∀ ρ : Valuation,
    (∀ t ∈ q.wellFormed, t.holds p ρ) ∧ (∀ t ∈ q.requires, t.holds p ρ) ∧
    ((∀ t ∈ q.ensures, t.holds p ρ) ↔ e.positive = true)

omit [Meaning] in
theorem sign {e : Schema.Example} {q : Plan} (ok : plan p e = some q) :
    q.positive = e.positive := by
  cases result : e.outcome <;>
    simp only [plan,result,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok <;>
    grind

theorem verified (ok : p.examples.all (check p) = true) : Verified p := by
  intro e he
  have checked := List.all_eq_true.mp ok e he
  unfold check questions at checked
  cases made : plan p e with
  | none => simp [made] at checked
  | some q =>
    simp only [made,Option.map_some,Option.any_some] at checked
    refine ⟨q,rfl,fun ρ => ?_⟩
    rw [← sign made,← meaning]
    intro t mem
    have yes := List.all_eq_true.mp checked t mem
    cases found : evaluate t with
    | none => simp [found] at yes
    | some v => exact (agrees (p := p) (ρ := ρ) found).2.mpr (by simpa [found] using yes)

/-- This route requires no other declarations. A new lemma or specification
    function must be verified separately before using a broader rule. -/
def declarations (p : Program) : Bool :=
  p.specFns.isEmpty && p.lemmas.isEmpty && p.examples.all (check p)

def verifyAt {α : Type} (r : Package.Replay α) (fuel : Nat) (bytes : List UInt8)
    (rows : List (List α)) : Option Program := do
  let q ← Package.verifyAt r fuel bytes rows
  guard (declarations q)
  return q

/-- The executable theorem and the example theorem concern the same
    program decoded from the supplied bytes. No external list of examples
    or polarity bits is an input. -/
theorem correct {α : Type} {r : Package.Replay α} {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}
    (ok : verifyAt r fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Package.Correct p ∧ Verified p ∧
    p.specFns = [] ∧ p.lemmas = [] := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,accepted,_,passed,rfl⟩ := ok
  simp [guard,declarations] at passed
  obtain ⟨specs,lemmas,examples⟩ := passed
  have exec := Package.correct accepted
  exact ⟨exec.1,exec.2,verified (List.all_eq_true.mpr examples),specs,lemmas⟩

#print axioms agrees
#print axioms verified
#print axioms correct
end Makoto.S1.Raw.Full.Goal.ExampleGoals.Scalar
