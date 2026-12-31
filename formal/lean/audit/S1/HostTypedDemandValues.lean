import HostTypedDemandPackage

/-! Concrete consequences of the checked path conditions. A sequence
    update writes an existing slot, and a subrange contains exactly
    the requested elements. No fallback or truncation is required. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}

variable {ty : Schema.Ty} {sp : Span} {u : Spec}

theorem written (ok : Defined p m v ⟨.SeqUpdate a b u,ty,sp⟩) :
    let old := (@mean m p v a).children
    let next := (@mean m p v ⟨.SeqUpdate a b u,ty,sp⟩).children
    let k := (@mean m p v b).num
    0 ≤ k ∧ k < old.length ∧ next.length = old.length ∧
      next[k.toNat]? = some (@mean m p v u) ∧
      ∀ j : Nat, j ≠ k.toNat → next[j]? = old[j]? := by
  rw [Defined] at ok
  obtain ⟨_,_,_,lo,hi⟩ := ok
  have bound : (@mean m p v b).num.toNat < (@mean m p v a).children.length := by omega
  dsimp only
  refine ⟨lo,hi,?_⟩
  rw [mean,Image.childrenNode,replace,if_pos lo,List.length_set,List.getElem?_set_self bound]
  exact ⟨rfl,rfl,fun _ diff => List.getElem?_set_ne (Ne.symm diff)⟩

theorem sliced (ok : Defined p m v ⟨.SeqSubrange a b u,ty,sp⟩) :
    let old := (@mean m p v a).children
    let next := (@mean m p v ⟨.SeqSubrange a b u,ty,sp⟩).children
    let lo := (@mean m p v b).num
    let hi := (@mean m p v u).num
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ old.length ∧ (next.length : Int) = hi - lo ∧
      ∀ j : Nat, (j : Int) < hi - lo →
        ∃ x, next[j]? = some x ∧ old[lo.toNat + j]? = some x := by
  rw [Defined] at ok
  obtain ⟨_,_,_,lo,order,hi⟩ := ok
  dsimp only
  refine ⟨lo,order,hi,?_⟩
  rw [mean,Image.childrenNode,slice]
  constructor
  · rw [List.length_take,List.length_drop]
    omega
  intro j inside
  have enough : j < (@mean m p v u).num.toNat - (@mean m p v b).num.toNat := by omega
  have bound : (@mean m p v b).num.toNat + j < (@mean m p v a).children.length := by omega
  rw [List.getElem?_take_of_lt enough,List.getElem?_drop]
  exact ⟨_,List.getElem?_eq_getElem bound,List.getElem?_eq_getElem bound⟩

theorem cast (ok : Defined p m v ⟨.Machine .Cast .U8 [a],ty,sp⟩) :
    let n := (@mean m p v a).num
    0 ≤ n ∧ n < 256 ∧ @mean m p v ⟨.Machine .Cast .U8 [a],ty,sp⟩ = @mean m p v a := by
  rw [Defined] at ok
  have range : 0 ≤ (@mean m p v a).num ∧ (@mean m p v a).num < 256 :=
    of_decide_eq_true (show decide (0 ≤ (@mean m p v a).num ∧ (@mean m p v a).num < 256) = true
      from ok.2)
  exact ⟨range.1,range.2,by rw [mean,if_pos rfl]⟩

theorem remainderNonzero (ok : Defined p m v ⟨.Binary .Mod a b,ty,sp⟩) :
    (@mean m p v b).num ≠ 0 := by
  rw [Defined] at ok
  exact ok.2.2 (.inr rfl)

#print axioms written
#print axioms sliced
#print axioms cast
#print axioms remainderNonzero
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
