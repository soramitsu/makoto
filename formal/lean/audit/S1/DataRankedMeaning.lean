import DataGoalMeaning

/-! Each group of specification equations has a level. Calls may
    depend on earlier groups at any argument. Inside one group
    only calls at a smaller argument measure may affect the body.
    No precondition is assumed, even at a recursive occurrence. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Order where
  level : Nat → Nat
  measure : Nat → List Image → Nat

def Earlier (p : Program) (r : Order) (j : Nat) (ys : List Image)
    (i : Nat) (xs : List Image) : Prop :=
  j < p.specFns.length ∧ (r.level j < r.level i ∨
    (r.level j = r.level i ∧ r.measure j ys < r.measure i xs))

instance (p : Program) (r : Order) (j : Nat) (ys : List Image)
    (i : Nat) (xs : List Image) : Decidable (Earlier p r j ys i xs) := by
  unfold Earlier
  infer_instance

def Agree (p : Program) (r : Order) (M N : Meaning) (i : Nat) (xs : List Image) : Prop :=
  ∀ j ys, Earlier p r j ys i xs →
    @Meaning.value M j ys = @Meaning.value N j ys ∧
    @Meaning.truth M j ys = @Meaning.truth N j ys

def Controlled (p : Program) (r : Order) : Prop :=
  ∀ {i f}, p.specFns[i]? = some f → ∀ {xs M N}, Agree p r M N i xs →
    @mean M p (.given f xs) f.body = @mean N p (.given f xs) f.body

noncomputable def value (p : Program) (r : Order) (i : Nat) (xs : List Image) : Image :=
  match p.specFns[i]? with
  | none => .unit
  | some f =>
    let call := fun j ys => if _h : Earlier p r j ys i xs then value p r j ys else Image.unit
    @mean ⟨call,fun j ys => (call j ys).yes⟩ p (.given f xs) f.body
termination_by (r.level i,r.measure i xs)
decreasing_by
  rcases _h.2 with h | ⟨eq,h⟩
  · exact Prod.Lex.left _ _ h
  · rw [eq]; exact Prod.Lex.right _ h

@[reducible] noncomputable def model (p : Program) (r : Order) : Meaning :=
  ⟨value p r,fun i xs => (value p r i xs).yes⟩

variable {p : Program} {r : Order} {M N : Meaning}

theorem follows (laws : Controlled p r) : Follows p (model p r) := by
  intro i f xs atFn
  suffices same : value p r i xs = @mean (model p r) p (.given f xs) f.body from
    ⟨same,iff_of_eq (congrArg Image.yes same)⟩
  rw [value,atFn]
  apply laws atFn
  intro j ys lt
  simp only [dif_pos lt]
  exact ⟨rfl,rfl⟩

theorem unique (laws : Controlled p r) (a : Follows p M) (b : Follows p N)
    (i : Nat) (xs : List Image) (bound : i < p.specFns.length) :
    @Meaning.value M i xs = @Meaning.value N i xs ∧
    @Meaning.truth M i xs = @Meaning.truth N i xs := by
  have atFn : p.specFns[i]? = some p.specFns[i] := List.getElem?_eq_getElem bound
  have same : Agree p r M N i xs := fun j ys lt => unique laws a b j ys lt.1
  have eq := laws atFn same
  exact ⟨(a _ _ _ atFn).1.trans (eq.trans (b _ _ _ atFn).1.symm),
    propext ((a _ _ _ atFn).2.trans ((iff_of_eq (congrArg Image.yes eq)).trans (b _ _ _ atFn).2.symm))⟩
termination_by (r.level i,r.measure i xs)
decreasing_by
  rcases lt.2 with h | ⟨eq,h⟩
  · exact Prod.Lex.left _ _ h
  · rw [eq]; exact Prod.Lex.right _ h

#print axioms follows
#print axioms unique
end Makoto.S1.Raw.Full.Goal.Ranked
