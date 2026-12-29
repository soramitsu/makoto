import DataErasedSourceProof

/-! An expression supplied as an integer argument must have an integer
    value, no formula truth, and no occurrences of bound names. These
    checks prevent capture when replacing a variable under a quantifier. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Transfer
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6100000

def integerResult : Term → Bool
  | .int _ | .neg _ | .pow _ | .len _ | .word .. | .tag .. => true
  | .bin op _ _ =>
    match op with
    | .add | .sub | .mul | .div | .mod | .tdiv | .tmod => true
    | _ => false
  | _ => false

def scalar (t : Term) := integerResult t && t.only (fun _ => false)

inductive Actual where
  | slot (i : Nat)
  | number (t : Term) (checked : scalar t = true)

def actual (t : Term) : Option Actual :=
  if h : scalar t = true then some (.number t h) else none

abbrev Arguments := Nat → Actual

def replace (r : Arguments) : Name → Term
  | .free i ty =>
    match r i with
    | .slot k => .var (.free k ty)
    | .number t _ => t
  | .bound i => .var (.bound i)

def allows (x : Var) : Bool :=
  match x.ty with
  | .Int _ | .MathInt => true
  | _ => false

def bindable (r : Arguments) (g : Obligation) : Bool :=
  g.binders.all fun x =>
    match r x.id with
    | .slot _ => true
    | .number .. => allows x

def binder (r : Arguments) (x : Var) : Option Var :=
  match r x.id with
  | .slot k => some {x with id := k}
  | .number .. => none

variable {r : Arguments} {ρ : Valuation} {p : Program}

noncomputable def assigned [Meaning] (p : Program) (r : Arguments) (ρ : Valuation) : Valuation :=
  fun x => (replace r x).val p ρ

theorem integer [Meaning] {t : Term} (ok : scalar t = true) :
    ∃ n, t.sem p ρ = (.int n,False) := by
  have take := (Bool.and_eq_true _ _).mp ok |>.1
  cases t <;> first | contradiction | exact ⟨_,rfl⟩ | skip
  case bin op a b => cases op <;> first | contradiction | exact ⟨_,rfl⟩

theorem supplied [Meaning] (x : Name) :
    (replace r x).sem p ρ = (assigned p r ρ x,False) := by
  unfold assigned Term.val
  cases x with
  | bound => rfl
  | free i ty =>
    simp only [replace]
    cases h : r i with
    | slot => rfl
    | number t ok =>
      obtain ⟨_,eq⟩ := integer (p := p) (ρ := ρ) ok
      simp only [eq]

theorem independent [Meaning] {t : Term} (ok : scalar t = true) (x : Nat) (d : Image) :
    t.val p (ρ.with (.bound x) d) = t.val p ρ := by
  exact congrArg Prod.fst (Term.steady ((Bool.and_eq_true _ _).mp ok).2
    (fun i ty => by simp [Valuation.with]) (fun _ hit => by contradiction))

theorem bound [Meaning] (x : Nat) (d : Image) :
    assigned p r (ρ.with (.bound x) d) = (assigned p r ρ).with (.bound x) d := by
  funext y
  cases y with
  | bound j => simp [assigned,replace,Term.val,Term.sem,Valuation.with]
  | free i ty =>
    have ne : Name.free i ty ≠ Name.bound x := by simp
    simp only [assigned,replace,Valuation.with,ne,↓reduceIte]
    cases value : r i with
    | slot k => simp [Term.val,Term.sem,Valuation.with]
    | number t ok => exact independent ok x d

theorem opened [Meaning] (ty : Ty) (x : Option Nat) (d : Image) :
    assigned p r (ρ.opened p ty x d) = (assigned p r ρ).opened p ty x d := by
  cases x with
  | none => rfl
  | some x => exact bound x _

#print axioms integer
#print axioms supplied
#print axioms independent
#print axioms bound
#print axioms opened
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Transfer
