import HostProjectedFieldsRead

/-! Read the two fields through a checked outward coercion. Only
    the two declared inequality forms receive this interpretation.
    Keep the original contract and its generated obligations intact. -/
namespace Makoto.S1.HostReserve.Projected.Fields
open Schema Raw Full
open Goal.WindowsMeaning Goal.WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {u : Goal.View} {γ : Scope}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {i j : Nat} {w : IntTy}
    {c : Clause} {m : Goal.Meaning} {v : Full.Value} {t : Store}
    {args : List Full.Value} {r s : Int} {ids : List Nat}

open Goal.Package EchoLock

def direct : Spec → Spec
  | ⟨.Lift ⟨.Field ⟨.Coerce a,_,_⟩ j,t,s⟩,ty,pos⟩ =>
    ⟨.Lift ⟨.Field a j,t,s⟩,ty,pos⟩
  | e => e

def expose (e : Spec) : Spec :=
  if Refinements.ordinary e then e else
    match e with
    | ⟨.Binary .Le a b,ty,pos⟩ => ⟨.Binary .Le (direct a) (direct b),ty,pos⟩
    | other => other

variable [m : Goal.Meaning]

theorem argument (ok : Counter.throughBase layout 2 j e = true) :
    Goal.mean p u (direct e) = ((u.cur 0).children[j]?).getD .unit := by
  unfold Counter.throughBase at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,rfl,_⟩ := of_decide_eq_true ok
  rfl

theorem result (ok : StatsConstructor.resultField layout 2 j e = true) :
    Goal.mean p u (direct e) = (u.result.children[j]?).getD .unit := by
  unfold StatsConstructor.resultField at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,rfl,_⟩ := of_decide_eq_true ok
  rfl

theorem ordered (decl : StatsRefinement.recognize p 2 = some layout)
    (valid : StatsRefinement.Valid p 2 v) (special : Refinements.ordinary e ≠ true)
    (source : (Counter.invariant layout 2 e = true ∧ u.cur 0 = Goal.image v) ∨
      (StatsConstructor.resultOrder layout 2 e = true ∧ u.result = Goal.image v)) :
    (Goal.mean p u (expose e)).yes := by
  obtain ⟨r,s,rfl,_,_,order⟩ := (StatsRefinement.valid_iff decl).mp valid
  unfold expose
  rw [if_neg special]
  rcases source with ⟨local',now⟩|⟨returned,now⟩
  · unfold Counter.invariant at local'
    split at local' <;> try contradiction
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp local'
    simp only [Goal.mean,argument left,argument right,now,Goal.meanBinary,Goal.judgedYes,
      StatsRefinement.value,Goal.image,number,List.map_cons,List.map_nil]
    exact order
  unfold StatsConstructor.resultOrder at returned
  split at returned <;> try contradiction
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp returned
  simp only [Goal.mean,result left,result right,now,Goal.meanBinary,Goal.judgedYes,
      StatsRefinement.value,Goal.image,number,List.map_cons,List.map_nil]
  exact order

#print axioms argument
#print axioms result
#print axioms ordered
end Makoto.S1.HostReserve.Projected.Fields
