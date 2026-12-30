import DataErasedTransfer

/-! Data expressions at proof calls may contain formulae as tests,
    but must themselves have a value with no additional truth component.
    Require that no bound name can be captured. Extend the traversal in
    DataErasedRename to these substitutes, including under all binders. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def data : Term → Bool
  | .prop _ | .not _ | .all .. | .any .. | .app .. => false
  | .bin op _ _ =>
    match op with
    | .add | .sub | .mul | .div | .mod | .tdiv | .tmod => true
    | _ => false
  | .pick _ _ _ _ a b => data a && data b
  | _ => true

def safe (t : Term) := data t && t.only (fun _ => false)

inductive Actual where
  | slot (i : Nat)
  | expression (t : Term) (ok : safe t = true)

def actual (t : Term) : Option Actual :=
  if h : safe t = true then some (.expression t h) else none

abbrev Arguments := Nat → Actual

def replace (r : Arguments) : Name → Term
  | .bound i => .var (.bound i)
  | .free i ty =>
    match r i with
    | .slot j => .var (.free j ty)
    | .expression t _ => t

noncomputable def assigned [Meaning] (p : Program) (r : Arguments) (ρ : Valuation) : Valuation :=
  fun x => (replace r x).val p ρ

variable [Meaning] {p : Program} {r : Arguments} {ρ : Valuation}

theorem silent {t : Term} (ok : data t = true) : (t.sem p ρ).2 = False := by
  induction t generalizing ρ with
  | bin op a b _ _ => cases op <;> first | rfl | contradiction
  | pick ty k x s a b _ ia ib =>
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Term.sem]
    split
    · exact ia l
    exact ib h
  | _ => first | rfl | contradiction

theorem supplied (x : Name) :
    (replace r x).sem p ρ = (assigned p r ρ x,False) := by
  apply Prod.ext
  · rfl
  cases x with
  | bound => rfl
  | free i ty =>
    simp only [replace]
    cases h : r i with
    | slot => rfl
    | expression t ok => exact silent (Bool.and_eq_true_iff.mp ok).1

theorem bound (x : Nat) (d : Image) :
    assigned p r (ρ.with (.bound x) d) = (assigned p r ρ).with (.bound x) d := by
  funext y
  cases y with
  | bound j => simp [assigned,replace,Term.val,Term.sem,Valuation.with]
  | free i ty =>
    have ne : Name.free i ty ≠ Name.bound x := by simp
    simp only [assigned,replace,Valuation.with,ne,↓reduceIte]
    cases h : r i with
    | slot j => simp [Term.val,Term.sem,Valuation.with]
    | expression t ok => exact Term.apartVal (Bool.and_eq_true_iff.mp ok).2 rfl

theorem opened (ty : Ty) (x : Option Nat) (d : Image) :
    assigned p r (ρ.opened p ty x d) = (assigned p r ρ).opened p ty x d := by
  cases x with
  | none => rfl
  | some x => exact bound x _

def change (r : Arguments) : Term → Term
  | .var x => replace r x
  | .int n => .int n
  | .prop b => .prop b
  | .node ty l a => .node ty l (change r a)
  | .nil => .nil
  | .cons a b => .cons (change r a) (change r b)
  | .bin op a b => .bin op (change r a) (change r b)
  | .word op w sg a b => .word op w sg (change r a) (change r b)
  | .not a => .not (change r a)
  | .neg a => .neg (change r a)
  | .bnot a => .bnot (change r a)
  | .test k a => .test k (change r a)
  | .pow a => .pow (change r a)
  | .ite c a b => .ite (change r c) (change r a) (change r b)
  | .all x ty a => .all x ty (change r a)
  | .any x ty a => .any x ty (change r a)
  | .len a => .len (change r a)
  | .get ty a i => .get ty (change r a) (change r i)
  | .set back a i v => .set back (change r a) (change r i) (change r v)
  | .fill n a => .fill n (change r a)
  | .field ty i a => .field ty i (change r a)
  | .update ty i a b => .update ty i (change r a) (change r b)
  | .isSome a => .isSome (change r a)
  | .tag ty a => .tag ty (change r a)
  | .payload ty k i a => .payload ty k i (change r a)
  | .app i a => .app i (change r a)
  | .part a i j => .part (change r a) (change r i) (change r j)
  | .loan a i j => .loan (change r a) (change r i) (change r j)
  | .splice a i j v => .splice (change r a) (change r i) (change r j) (change r v)
  | .pick ty k x s a b => .pick ty k x (change r s) (change r a) (change r b)



theorem meaning (t : Term) : (change r t).sem p ρ = t.sem p (assigned p r ρ) := by
  induction t generalizing ρ with
  | var x => exact supplied x
  | int | prop | nil => rfl
  | all x ty a ih | any x ty a ih =>
    simp only [change,Term.sem,ih,bound]
  | node _ _ a ih | not a ih | neg a ih | bnot a ih | test _ a ih | pow a ih | len a ih
  | fill _ a ih | field _ _ a ih | isSome a ih | tag _ a ih | payload _ _ _ a ih | app _ a ih =>
    simp only [change,Term.sem,ih]
  | cons a b ia ib | bin _ a b ia ib | word _ _ _ a b ia ib | get _ a b ia ib | update _ _ a b ia ib =>
    simp only [change,Term.sem,ia,ib]
  | ite a b c ia ib ic | set _ a b c ia ib ic | part a b c ia ib ic | loan a b c ia ib ic =>
    simp only [change,Term.sem]
    rw [ia,ib,ic]
  | splice a b c d ia ib ic id =>
    simp only [change,Term.sem,ia,ib,ic,id]
  | pick ty k x s a rest is ia ir =>
    simp only [change,Term.sem,is,ia,ir,opened]

#print axioms silent
#print axioms supplied
#print axioms bound
#print axioms opened
#print axioms meaning
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
