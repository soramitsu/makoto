import DataArithmeticInstances

/-! Expand specifications in value positions, using their checked definition
    equations. The two-element sequence builder is handled directly when the
    ordinary renderer cannot represent a push. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Expansion
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

section
def pair (x : Term) :=
  Term.node (.Seq .MathInt) .list (.cons (.bin .mod x (.int 256))
    (.cons (.bin .div x (.int 256)) .nil))

def application (p : Schema.Program) (i : Nat) (args : Term) : Term :=
  match expand p false i args with
  | some body => body
  | none => match args with
    | .cons x .nil => if Law.lookup p i [0] Law.encodes then pair x else .app i args
    | _ => .app i args

def count (t : Term) : Term :=
  match t with
  | .node _ .list args => match listArgs args with
    | some xs => .int xs.length
    | none => .len t
  | _ => .len t

def select (ty : Schema.Ty) (t u : Term) : Term :=
  match t,u with
  | .node _ .list args,.int i =>
    match listArgs args with
    | some xs => if 0 ≤ i then xs[i.toNat]?.getD (.get ty t u) else .get ty t u
    | none => .get ty t u
  | _,_ => .get ty t u

variable {p : Schema.Program} [m : Meaning] {i : Nat} {ρ : Valuation}

theorem pairValue (facts : Follows p m) (ok : Law.lookup p i [0] Law.encodes = true)
    (x : Term) : (pair x).val p ρ = (Term.app i (.cons x .nil)).val p ρ := by
  simp only [Law.lookup,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨f,index,params,body⟩ := ok
  unfold Law.encodes at body
  split at body <;> try contradiction
  rename_i shape
  rw [Term.valApp,(facts _ _ _ index).1,shape]
  simp only [mean,View.given,params]
  rw [show "256".toInt?.getD 0 = 256 by cbv]
  rfl

theorem applied (facts : Follows p m) (j : Nat) (args : Term) :
    (application p j args).val p ρ = (Term.app j args).val p ρ := by
  unfold application
  split
  · rename_i body hit
    exact (asValue facts ρ hit).symm
  split <;> try rfl
  split
  · exact pairValue facts (by assumption) _
  rfl

theorem counted (t : Term) :
    (count t).val p ρ = (Term.len t).val p ρ := by
  unfold count
  split <;> try rfl
  split <;> try rfl
  rename_i xs read
  rw [chained read]
  simp [chainVal]

theorem selected (ty : Schema.Ty) (t u : Term) :
    (select ty t u).val p ρ = (Term.get ty t u).val p ρ := by
  unfold select
  split <;> try rfl
  split <;> try rfl
  rename_i xs read
  split <;> try rfl
  rename_i lo
  rw [chained read]
  generalize hj : (Int.toNat _) = j
  cases at' : xs[j]? with
  | none => rfl
  | some x =>
    simp only [Term.valGet,Term.valNode,Term.valInt,chainVal,Image.childrenNode,Image.numInt,nth,
      if_pos lo,List.getElem?_map,hj,at',Option.map_some,Option.getD_some]
end

/-! Normalize calls below arithmetic, literal sequence and projection
    constructors. Compare two known finite lists pointwise. -/
section
def normalize (p : Schema.Program) : Term → Term
  | .bin op x y => .bin op (normalize p x) (normalize p y)
  | .word op w s x y => .word op w s (normalize p x) (normalize p y)
  | .neg x => .neg (normalize p x)
  | .cons x y => .cons (normalize p x) (normalize p y)
  | .node t l args => .node t l (normalize p args)
  | .len x => count (normalize p x)
  | .get t x y => select t (normalize p x) (normalize p y)
  | .set q x y z => .set q (normalize p x) (normalize p y) (normalize p z)
  | .app i args => application p i (normalize p args)
  | x => x

def pointwise : List Term → List Term → Term
  | [],[] => .prop true
  | x::xs,y::ys => .and (x.eq y) (pointwise xs ys)
  | _,_ => .prop false

def equality (x y : Term) : Term :=
  match x,y with
  | .node _ .list a,.node _ .list b =>
    match listArgs a,listArgs b with
    | some xs,some ys => pointwise xs ys
    | _,_ => x.eq y
  | _,_ => x.eq y

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation}

theorem normalized (facts : Follows p m) (t : Term) :
    (normalize p t).val p ρ = t.val p ρ := by
  induction t <;> try rfl
  all_goals simp [normalize,counted,selected,applied facts,Term.valApp, *]

theorem compared (xs ys : List Term) :
    (pointwise xs ys).holds p ρ ↔ xs.map (·.val p ρ) = ys.map (·.val p ρ) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pointwise]
  | cons x xs ih => cases ys <;> simp [pointwise,ih]

theorem sameLists (x y : Term) :
    (equality x y).holds p ρ ↔ x.val p ρ = y.val p ρ := by
  unfold equality
  split <;> try rfl
  split <;> try rfl
  rename_i left right
  rw [chained left,chained right]
  simp [compared,chainVal]
end

/-! Preserve the polarity of the claim. Only value slots of comparisons
    use the value expansion and no substitution crosses a quantifier. -/
section
def statement (p : Schema.Program) : Term → Term
  | .bin .and a b => .bin .and (statement p a) (statement p b)
  | .bin .or a b => .bin .or (statement p a) (statement p b)
  | .bin .imp a b => .bin .imp (statement p a) (statement p b)
  | .bin .iff a b => .bin .iff (statement p a) (statement p b)
  | .not a => .not (statement p a)
  | .bin .eq a b => equality (normalize p a) (normalize p b)
  | .bin op a b => .bin op (normalize p a) (normalize p b)
  | a => a

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation}

theorem equivalent (facts : Follows p m) (t : Term) :
    (statement p t).holds p ρ ↔ t.holds p ρ := by
  induction t <;> try rfl
  case not a ih => simp [statement,ih]
  case bin op a b ih jh =>
    cases op <;> simp [statement,sameLists,normalized facts,ih,jh] <;> rfl
end

#print axioms pairValue
#print axioms applied
#print axioms counted
#print axioms selected
#print axioms normalized
#print axioms compared
#print axioms sameLists
#print axioms equivalent
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Expansion
