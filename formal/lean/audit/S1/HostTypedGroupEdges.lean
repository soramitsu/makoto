import HostTypedGroupCoordinates

/-! Check every target and its original arity before comparing
    the two declarations. A caller can refer to a later declaration
    provided the proposed ordering justifies the dependency. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : SpecFn} {xs ys : List Image}
    {i j key n : Nat} {M N : Meaning} {v w : View}
    {e a b : Spec} {es : List Spec} {keys : List Nat}
variable {u : Scheme} {s : State} {f : SpecFn}

def allowed (a b : Rule) (g : SpecFn) (s : State) (es : List Spec) :=
  decide (b.group < a.group) || (decide (b.group = a.group) &&
    compare g es s (decide (b.phase < a.phase)) a.positions b.positions)

def edge (p : Schema.Program) (u : Scheme) (i : Nat) (s : State) (j : Nat)
    (es : List Spec) :=
  (p.specFns[j]?).any fun g =>
    decide (es.length = g.params.length) && allowed (rule u i) (rule u j) g s es

theorem earlier (scope : Scope p i xs s v) (hit : edge p u i s j es = true) :
    Less p u (j,@means M p v es) (i,xs) := by
  obtain ⟨g,idx,test⟩ := (Option.any_eq_true ..).mp hit
  obtain ⟨f,source,cur⟩ := scope.source
  refine ⟨(List.getElem?_eq_some_iff.mp idx).choose,Prod.lex_def.mpr ?_⟩
  have prior := (Bool.and_eq_true_iff.mp test).2
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at prior
  rcases prior with lt | ⟨same,drop⟩
  · exact Or.inl lt
  refine Or.inr ⟨same,?_⟩
  have lower := compares (M:=M) scope (fits u i) drop
  simp only [counts,cur] at lower
  simp only [measure,idx,source]
  exact lower

theorem called (h : Agree p u M N i xs) (scope : Scope p i xs s v)
    (args : @means M p v es = @means N p v es) (ok : edge p u i s j es = true)
    (ty : Ty) (sp : Span) :
    @mean M p v ⟨.Call j es,ty,sp⟩ = @mean N p v ⟨.Call j es,ty,sp⟩ := by
  have eq := h _ _ (earlier (M:=N) scope ok)
  simp only [mean,args,eq.1,eq.2]

#print axioms earlier
#print axioms called
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
