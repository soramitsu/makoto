import HostFiniteDivModel

/-! A row states the typed slots and hypotheses it uses. Additional
    hypotheses in the generated obligations need no assumptions. -/
namespace Makoto.S1.HostReserve.VC.Package.DivRem
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev intTy : Schema.Ty := .Int .I32
abbrev opt : Schema.Ty := .Option intTy
def i (k : Nat) := Term.var (.free k intTy)
def b (k : Nat) := Term.var (.free k .Bool)
def r (k : Nat) := Term.var (.free k opt)
def absent := Term.node opt .none .nil
def present (t : Term) := Term.node opt .some (.cons t .nil)
def app (j : Nat) (x y : Term) := Term.app j (.cons x (.cons y .nil))

inductive Part where
  | quotient
  | remainder

def Part.spec : Part → Nat | .quotient => 2 | .remainder => 3
def Part.op : Part → Goal.Op | .quotient => .tdiv | .remainder => .tmod
def Part.result (a : Part) (x y : Int) : Int := numeric a.op x y

def contract (a : Part) (x y t : Term) : Term :=
  .pick opt (some 1) (some 1) t
    ((app 0 x y).and ((Term.var (.bound 1)).eq (app a.spec x y)))
    (.pick opt (some 0) none t (.not (app 0 x y)) (.prop false))

structure Rule where
  types : List (Nat × Schema.Ty)
  facts : List Term
  claim : Term

def Rule.matches (u : Rule) (g : Obligation) : Bool :=
  (u.types.all fun (j,t) =>
    g.binders.any fun v => decide (v.ty = t ∧ v.name = .free j t)) &&
  (u.facts.all fun h => decide (h ∈ g.hyps)) && decide (u.claim = g.claim)

variable {p : Schema.Program} {ρ : Valuation} {x y t : Term} {n d : Int}
  {u : Rule} {g : Obligation} [Meaning]

def Rule.Valid (p : Schema.Program) (u : Rule) :=
  ∀ ρ : Valuation, (∀ j t, (j,t) ∈ u.types → Fit p false t (ρ (.free j t))) →
  (∀ h ∈ u.facts, h.holds p ρ) → u.claim.holds p ρ

theorem Rule.sound (good : u.Valid p) (ok : u.matches g = true) : g.Valid p := by
  simp only [Rule.matches,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨typed,prior⟩,eq⟩ := ok
  intro ρ fit facts
  rw [← eq]
  refine good ρ ?_ (fun h mem => facts _ (prior h mem))
  intro j t mem
  obtain ⟨v,inside,ty,name⟩ := typed (j,t) mem
  have known := fit v inside
  rw [ty,name] at known
  exact known

theorem calculated (law : Equations) (a : Part) (x y : Int) :
    Meaning.value a.spec [.int x,.int y] = .int (a.result x y) := by
  cases a
  · exact law.quot x y
  · exact law.rem x y

theorem someContract (law : Equations) (a : Part) {v : Image}
    (held : t.val p ρ = .node .some [v])
    (left : x.val p (ρ.with (.bound 1) v) = .int n)
    (right : y.val p (ρ.with (.bound 1) v) = .int d) :
    (contract a x y t).holds p ρ ↔ legal n d ∧ v = .int (a.result n d) := by
  simp only [contract,Term.holdsPick,held]
  change (app 0 x y).holds p (ρ.with (.bound 1) v) ∧
    (Term.var (.bound 1)).val p (ρ.with (.bound 1) v) =
      (app a.spec x y).val p (ρ.with (.bound 1) v) ↔ _
  have guardEq : (app 0 x y).holds p (ρ.with (.bound 1) v) ↔ legal n d := by
    change Meaning.truth 0 [(x.val p _),(y.val p _)] ↔ _
    rw [left,right,law.defined]
  rw [guardEq]
  simp only [app,Term.valApp,Term.valCons,Term.valNil,Image.childrenNode,left,right,
    calculated law]
  rfl

theorem noneContract (law : Equations) (a : Part)
    (held : t.val p ρ = .node .none []) (left : x.val p ρ = .int n)
    (right : y.val p ρ = .int d) : (contract a x y t).holds p ρ ↔ ¬legal n d := by
  simp only [contract,Term.holdsPick,held]
  change ¬Meaning.truth 0 [(x.val p ρ),(y.val p ρ)] ↔ _
  rw [left,right,law.defined]

def vars : List (Nat × Schema.Ty) := [(0,intTy),(1,intTy)]

omit [Meaning] in
theorem integers (typed : ∀ j t, (j,t) ∈ vars → Fit p false t (ρ (.free j t))) :
    ∃ n d, ρ (.free 0 intTy) = .int n ∧ ρ (.free 1 intTy) = .int d := by
  have first := typed 0 intTy (by simp [vars])
  have second := typed 1 intTy (by simp [vars])
  generalize e : ρ (.free 0 intTy) = a at first
  generalize h : ρ (.free 1 intTy) = b at second
  cases first
  cases second
  exact ⟨_,_,rfl,rfl⟩

#print axioms someContract
#print axioms noneContract
end Makoto.S1.HostReserve.VC.Package.DivRem
