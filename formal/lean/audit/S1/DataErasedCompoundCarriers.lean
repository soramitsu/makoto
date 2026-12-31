import DataErasedCompoundTerms

/-! Carrier checks use exactly the caller's declared binders and known
    equalities. An arbitrary data expression can use such an equality.
    Numerical ranges and array lengths remain hypotheses in the specialized
    declaration. Carrier membership alone does not establish them. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def numberType : Ty → Bool
  | .Int _ | .MathInt => true
  | _ => false

def cells : Ty → Option Ty
  | .Slice t | .Array t _ => some t
  | _ => none

def compatible (a b : Ty) :=
  decide (a = b) || (numberType a && numberType b) || (cells a).any fun t => decide (cells b = some t)

def known (xs : List Var) (hs : List Term) (ty : Ty) (t : Term) :=
  xs.any fun x => compatible x.ty ty &&
    let a := Term.var x.name
    decide (a = t ∨ a.eq t ∈ hs ∨ t.eq a ∈ hs)

def boolean : Term → Bool
  | .node .Bool (.bool _) .nil | .test .. | .bnot _ | .isSome _ => true
  | _ => false

def basic (xs : List Var) (hs : List Term) (ty : Ty) (t : Term) :=
  known xs hs ty t || (numberType ty && Transfer.scalar t) ||
    (decide (ty = .Bool) && boolean t)

variable {p : Program} {a b ty t : Ty} {x : Image} {ys : List Image}

theorem numbers (ok : numberType ty = true) (n : Int) : Fit p false ty (.int n) := by
  cases ty <;> first | contradiction | exact .math | exact .int (by simp)

theorem list (layout : cells ty = some t) (all : ∀ x ∈ ys, Fit p false t x) :
    Fit p false ty (.node .list ys) := by
  cases ty <;> simp only [cells,Option.some.injEq] at layout <;> try contradiction
  all_goals subst t
  · exact .list (by simp) all
  exact .slice (by simp) all

theorem contents (layout : cells ty = some t) (ok : Fit p false ty x) :
    x = .node .list x.children ∧ ∀ d ∈ x.children, Fit p false t d := by
  cases ok <;> simp only [cells,Option.some.injEq] at layout <;> try contradiction
  all_goals subst t; exact ⟨rfl,by assumption⟩

theorem convert (can : compatible a b = true) (h : Fit p false a x) : Fit p false b x := by
  simp only [compatible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at can
  rcases can with (rfl|⟨num,num'⟩)|⟨t,fromA,toB⟩
  · exact h
  · cases h <;> first | contradiction | exact numbers num' _
  obtain ⟨same,all⟩ := contents fromA h
  rw [same]
  exact list toB all

variable [Meaning] {xs : List Var} {hs : List Term} {u : Term} {ρ : Valuation}

theorem fromContext (bound : Transfer.Bound p ρ xs) (facts : Transfer.Facts p ρ hs)
    (ok : known xs hs ty u = true) : Fit p false ty (u.val p ρ) := by
  simp only [known,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨d,mem,can,eq⟩ := ok
  have cast := convert can (bound d mem)
  rcases eq with rfl|eq|eq
  · exact cast
  · rw [← Term.holdsEq.mp (facts _ eq)]
    exact cast
  rw [Term.holdsEq.mp (facts _ eq)]
  exact cast

theorem fromBasic (bound : Transfer.Bound p ρ xs) (facts : Transfer.Facts p ρ hs)
    (ok : basic xs hs ty u = true) : Fit p false ty (u.val p ρ) := by
  simp only [basic,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (yes|⟨num,scalar⟩)|⟨rfl,bit⟩
  · exact fromContext bound facts yes
  · obtain ⟨n,same⟩ := Transfer.integer (p := p) (ρ := ρ) scalar
    rw [Term.val,same]
    exact numbers num n
  unfold boolean at bit
  split at bit <;> first | contradiction | exact .bool

#print axioms numbers
#print axioms list
#print axioms contents
#print axioms convert
#print axioms fromContext
#print axioms fromBasic
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
