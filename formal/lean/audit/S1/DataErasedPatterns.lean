import DataErasedTableVerify

/-! Arithmetic rules are proved on ordinary terms and instantiated with
    checked binder positions. The actual claim must match, all premises
    must be present and integer images can only be assumed for declared
    integer binders. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def zig (n : Int) := if 0 ≤ n then 2*n else -2*n-1
def unzig (n : Int) := if n%2 = 0 then n/2 else -(n/2)-1

/-- Private meanings for intermediate proof contracts. The original
    executable returns a Boolean with postcondition `result`. Neither
    depends on the interpretation of a specification function. -/
abbrev words : Meaning where
  value
    | 14,[n] => .int (zig n.num)
    | 15,[n] => .int (unzig n.num)
    | _,_ => .unit
  truth _ _ := False

section
variable [Meaning]

structure Pattern where
  facts : List Term
  asks : Term
  ints : List Term := []

def Pattern.Valid (q : Pattern) : Prop := ∀ (p : Program) (ρ : Valuation),
    (∀ t ∈ q.ints, ∃ n, t.val p ρ = .int n) →
    (∀ t ∈ q.facts, t.holds p ρ) → q.asks.holds p ρ

def intBinder (x : Var) : Bool := match x.ty with
  | .Int _ => true
  | _ => false

def Pattern.applies (q : Pattern) (g : Obligation) : Bool :=
  decide (g.claim = q.asks) && q.facts.all (fun t => decide (t ∈ g.hyps)) &&
  q.ints.all (fun t => g.binders.any (fun x => intBinder x && decide (.var x.name = t)))

theorem Pattern.sound {p : Program} {q : Pattern} {g : Obligation}
    (proved : q.Valid) (ok : q.applies g = true) : g.Valid p := by
  simp only [Pattern.applies,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨same,facts⟩,ints⟩ := ok
  intro ρ typed haveFacts
  rw [same]
  refine proved p ρ (fun t member => ?_) (fun t member =>
    haveFacts _ (of_decide_eq_true (List.all_eq_true.mp facts _ member)))
  obtain ⟨x,inside,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp ints _ member)
  obtain ⟨ty,eq⟩ := Bool.and_eq_true _ _ |>.mp yes
  rw [← of_decide_eq_true eq,Term.valVar]
  have good := typed x inside
  generalize h : x.ty = type at good
  cases type <;> simp [intBinder,h] at ty
  generalize ρ x.name = v at good ⊢
  cases good
  exact ⟨_,rfl⟩

end

attribute [local instance] words

def slot (g : Obligation) (i : Nat) : Term :=
  (g.binders[i]?.map fun x => Term.var x.name).getD .nil

abbrev Checked := { q : Pattern // q.Valid }

theorem checked {p : Program} {g : Obligation} {qs : List Checked}
    (ok : qs.any (fun q => q.val.applies g) = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Pattern.sound q.property yes

theorem judgedYes (P : Prop) : (judged P = .node (.bool true) []) = P := by
  classical
  simp [judged,Image.bool]

theorem judgedNo (P : Prop) : (judged P = .node (.bool false) []) = ¬ P := by
  classical
  simp [judged,Image.bool]

#print axioms Pattern.sound
#print axioms checked
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
