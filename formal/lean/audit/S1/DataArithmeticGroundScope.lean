import DataArithmeticExpansion
import HostArrayLiteral

/-! Finite environments for closed expression checks. A lookup must be
    justified in the current valuation, including after shadowing a bound name. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ClosedTerms
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

section
abbrev Bindings := Nat → Option Image

def Matches (e : Bindings) (ρ : Valuation) :=
  ∀ i d, e i = some d → ρ (.bound i) = d

def bind (e : Bindings) (i : Nat) (d : Image) : Bindings :=
  fun j => if j = i then some d else e j

def opened (p : Schema.Program) (e : Bindings) (ty : Schema.Ty) (x : Option Nat)
    (d : Image) : Bindings :=
  match x with
  | none => e
  | some i => bind e i (Goal.inside p ty 1 0 d)

abbrev Known (p : Schema.Program) (e : Bindings) (t : Term) :=
  {d : Image // ∀ [m : Meaning] (ρ : Valuation), Follows p m → Matches e ρ → t.val p ρ = d}

abbrev Decided (p : Schema.Program) (e : Bindings) (t : Term) :=
  {b : Bool // ∀ [m : Meaning] (ρ : Valuation), Follows p m → Matches e ρ →
    (t.holds p ρ ↔ b = true)}

variable {e : Bindings} {ρ : Valuation}

theorem updated (ok : Matches e ρ) (i : Nat) (d : Image) :
    Matches (bind e i d) (ρ.with (.bound i) d) := by
  intro j y found
  by_cases same : j = i
  · subst j
    simp only [bind,if_true,Option.some.injEq] at found
    simp [Valuation.with,found]
  · simp only [bind,if_neg same] at found
    simp [Valuation.with,same,ok _ _ found]

theorem entered (ok : Matches e ρ) (p : Schema.Program) (ty : Schema.Ty) (x : Option Nat)
    (d : Image) : Matches (opened p e ty x d) (ρ.opened p ty x d) := by
  cases x with
  | none => exact ok
  | some i => exact updated ok _ _

def leafEqual (x y : Image) : Option {b : Bool // (x = y ↔ b = true)} :=
  match x,y with
  | .node a [],.node b [] => some ⟨decide (a = b),by simp⟩
  | _,_ => none
end

/-! Enumerate a guarded mathematical-integer quantifier only when its
    own guards prove the interval sufficient. A nested lower bound may refer
    to an already bound nonnegative integer. -/
section
abbrev Extent (p : Schema.Program) (e : Bindings) (i : Nat) (a : Term) :=
  {n : Nat // ∀ [m : Meaning] (ρ : Valuation), Follows p m → Matches e ρ →
    ∀ z : Int, (0 ≤ z → z < n → a.holds p (ρ.with (.bound i) (.int z))) →
      a.holds p (ρ.with (.bound i) (.int z))}

def nested (p : Schema.Program) (e : Bindings) (i : Nat) :
    (a : Term) → Option (Extent p e i a)
  | .bin .imp (.bin .and (.bin .le (.var (.bound j)) (.var (.bound k)))
      (.bin .lt (.var (.bound l)) upper)) _ => do
    let ⟨n,top⟩ ← ArrayExamples.integer none upper
    if names : k = i ∧ l = i ∧ j ≠ i then
      match got : e j with
      | none => none
      | some d =>
        if pos : 0 ≤ d.num then
          return ⟨n.toNat,by
            intro _ ρ _ env z h
            obtain ⟨rfl,rfl,distinct⟩ := names
            rw [Term.holdsImp,Term.holdsAnd] at h ⊢
            intro guards
            have bounds := guards
            simp [top p _ (ArrayExamples.noBinding _),Valuation.with,distinct,env j _ got] at bounds
            exact h (by omega) (by omega) guards⟩
        else none
    else none
  | _ => none

def extent (p : Schema.Program) (e : Bindings) (i : Nat) (a : Term) :
    Option (Extent p e i a) :=
  match ArrayExamples.extent i a with
  | some ⟨n,ok⟩ => some ⟨n,by
      intro _ ρ _ _ z h
      exact ok p _ z (ArrayExamples.bound ρ i z) h⟩
  | none => nested p e i a

def every (p : Schema.Program) (e : Bindings) (i : Nat) (a : Term)
    (one : ∀ j : Nat, Option (Decided p (bind e i (.int j)) a)) : (n : Nat) →
    Option {b : Bool // ∀ [m : Meaning] (ρ : Valuation), Follows p m → Matches e ρ →
      ((∀ j : Nat, j < n → a.holds p (ρ.with (.bound i) (.int j))) ↔ b = true)}
  | 0 => some ⟨true,by intro _ ρ _ _; simp⟩
  | n+1 => do
    let ⟨v,prior⟩ ← every p e i a one n
    let ⟨b,last⟩ ← one n
    return ⟨v && b,by
      intro _ ρ facts env
      rw [Bool.and_eq_true,← prior ρ facts env,← last _ facts (updated env _ _)]
      constructor
      · exact fun all => ⟨fun j hj => all j (by omega),all n (by omega)⟩
      · intro pair j hj
        by_cases same : j = n
        · subst j; exact pair.2
        exact pair.1 j (by omega)⟩

def universal (p : Schema.Program) (e : Bindings) (i : Nat) (a : Term)
    (one : ∀ j : Nat, Option (Decided p (bind e i (.int j)) a)) :
    Option (Decided p e (.all i .MathInt a)) := do
  let ⟨n,enough⟩ ← extent p e i a
  guard (n ≤ 64)
  let ⟨v,all⟩ ← every p e i a one n
  return ⟨v,by
    intro _ ρ facts env
    rw [Term.holdsAll,← all ρ facts env]
    constructor
    · exact fun h j _ => h _ .math
    intro h d fit
    cases fit with
    | @math z =>
      apply enough ρ facts env z
      intro lo hi
      have same : (z.toNat : Int) = z := by omega
      simpa only [same] using h z.toNat (by omega)⟩
end

/-! The value and proposition projections are kept distinct. A failed
    comparison produces no evidence in either polarity. -/
section
def comparison (p : Schema.Program) (e : Bindings) (a b : Term)
    (x : Known p e a) (y : Known p e b) : (op : Op) → Option (Decided p e (.bin op a b))
  | .eq => do
    let ⟨v,yes⟩ ← leafEqual x.val y.val
    return ⟨v,by
      intro _ ρ facts env
      rw [Term.holdsEq,x.property ρ facts env,y.property ρ facts env,yes]⟩
  | .ne => do
    let ⟨v,yes⟩ ← leafEqual x.val y.val
    return ⟨!v,by
      intro _ ρ facts env
      rw [Term.holdsNe,x.property ρ facts env,y.property ρ facts env,ne_eq,yes]
      cases v <;> simp⟩
  | .lt => some ⟨decide (x.val.num < y.val.num),by
      intro _ ρ facts env
      rw [Term.holdsLt,x.property ρ facts env,y.property ρ facts env,decide_eq_true_iff]⟩
  | .le => some ⟨decide (x.val.num ≤ y.val.num),by
      intro _ ρ facts env
      rw [Term.holdsLe,x.property ρ facts env,y.property ρ facts env,decide_eq_true_iff]⟩
  | .gt => some ⟨decide (x.val.num > y.val.num),by
      intro _ ρ facts env
      rw [Term.holdsGt,x.property ρ facts env,y.property ρ facts env,decide_eq_true_iff]⟩
  | .ge => some ⟨decide (x.val.num ≥ y.val.num),by
      intro _ ρ facts env
      rw [Term.holdsGe,x.property ρ facts env,y.property ρ facts env,decide_eq_true_iff]⟩
  | _ => none
end

#print axioms leafEqual
#print axioms nested
#print axioms extent
#print axioms every
#print axioms universal
#print axioms comparison

#print axioms updated
#print axioms entered
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ClosedTerms
