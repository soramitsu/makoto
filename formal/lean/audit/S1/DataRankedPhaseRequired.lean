import DataRankedPhaseInvariant
import DataRankedPhaseCases

/-! A mutually recursive pair exchanges argument positions.
    Its exit calls a later helper on a literal. Every passing
    plan must choose different parameters, tie the pair at one
    level, and place the helper strictly below both. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Synthesis
namespace Required
open Cases (sp x lit prop decl)

def y : Spec := ⟨.Local 1,.MathInt,sp⟩
def test : Spec := prop (.Binary .Gt y (lit "0"))
def dec : Spec := ⟨.Binary .Sub y (lit "1"),.MathInt,sp⟩
def pair (name : String) (body : Spec) : SpecFn :=
  {(decl name body) with params := [0,1],locals :=
    [⟨.Source "x" 0,.MathInt,false,false,sp⟩,⟨.Source "y" 0,.MathInt,false,false,sp⟩]}
def start := pair "first" (prop (.Not (prop (.Call 1 [y,x]))))
def middle := pair "second" (prop (.If test (prop (.Call 0 [dec,x])) (prop (.Call 2 [lit "0"]))))
def last := decl "base" (prop (.Bool true))
def group : Program := ⟨"phase",["main"],[],[],[start,middle,last],[],[],[],none⟩
def orderOf : Plan := ⟨fun i => if i < 2 then 1 else 0,fun i => if i = 1 then 1 else 0⟩
def phases (i : Nat) := if i = 0 then 1 else 0

theorem admitted : check group ⟨orderOf,phases⟩ 2 = true := by cbv

theorem found : (discover group 2 108).isSome = true := by
  have legal : Eligible group orderOf := by
    intro i
    match i with
    | 0 | 1 | 2 => simp [group,orderOf,keys,start,middle,last,pair,decl]
    | k+3 => simp [group,orderOf]
  exact (complete (by cbv)).mpr ⟨orderOf,phases,legal,admitted⟩

variable {p : Program} {u : Schedule} {i j n : Nat} {s : Facts} {args : List Spec}
    {e c yes no : Spec}

theorem edge (passed : accepts p u i n s (prop (.Call j args)) = true) :
    prior p u.plan i j = true ∨ (s.armed = true ∧ descends p u.plan i j s.small args = true) ∨
    forward p u i j args = true := by
  cases n with
  | zero =>
    simp only [accepts,prop,visit,Bool.and_eq_true,Bool.or_eq_true] at passed
    exact passed.2.imp_right Or.inl
  | succ =>
    simp only [accepts,prop,visit,descend,Bool.and_eq_true,Bool.or_eq_true] at passed
    rcases passed with ⟨_,h⟩|⟨_,h⟩
    · exact h.imp_right Or.inl
    exact .inr (.inr h)

theorem inside (passed : accepts p u i 2 s (prop (.Not e)) = true) :
    accepts p u i 1 s e = true := by
  rw [accepts,Bool.or_eq_true] at passed
  rcases passed with old|new
  · rw [accepts,Bool.or_eq_true]
    exact .inl (by simpa only [prop,visit] using old)
  exact new

theorem branches (passed : accepts p u i 2 (.start false) (prop (.If c yes no)) = true) :
    accepts p u i 1 (.start (guarded (u.plan.key i) true c)) yes = true ∧
    accepts p u i 1 (.start (guarded (u.plan.key i) false c)) no = true := by
  rw [accepts,Bool.or_eq_true] at passed
  rcases passed with old|new
  · simp only [prop,visit,Bool.and_eq_true,Facts.start,Bool.false_or] at old
    exact ⟨Bool.or_eq_true_iff.mpr (.inl old.1.2),Bool.or_eq_true_iff.mpr (.inl old.2)⟩
  simp only [descend,prop,Facts.start,Bool.false_or,Bool.and_eq_true] at new
  exact ⟨new.1.2,new.2⟩

theorem forced (passed : check group u 2 = true) :
    u.plan.key 0 = 0 ∧ u.plan.key 1 = 1 ∧ u.plan.level 0 = u.plan.level 1 ∧
    u.plan.level 2 < u.plan.level 1 ∧ phase group u 1 < phase group u 0 := by
  have first : accepts group u 0 2 (.start false) start.body = true :=
    List.all_eq_true.mp passed (start,0) (List.mem_zipIdx_iff_getElem?.mpr (by rfl))
  have second : accepts group u 1 2 (.start false) middle.body = true :=
    List.all_eq_true.mp passed (middle,1) (List.mem_zipIdx_iff_getElem?.mpr (by rfl))
  simp only [start,middle,pair,decl] at first second
  have a := edge (inside first)
  have b := edge (branches second).1
  have c := edge (branches second).2
  simp only [prior,decide_eq_true_eq,Facts.start,forward,descends,Bool.and_eq_true,beq_iff_eq] at a b c
  have tied : u.plan.level 0 = u.plan.level 1 := by omega
  have helper : u.plan.level 2 < u.plan.level 1 := by
    rcases c with h|⟨armed,_⟩|⟨_,pass⟩
    · exact h.2
    · simp [guarded,comparison,nonempty,test,prop,y,lit,threshold,Cases.zero] at armed
    · simp [group,last,decl,List.lookup] at pass
      split at pass <;> simp [passing,lit] at pass
  rcases a with h | ⟨h,_⟩ | ⟨⟨_,before⟩,pass⟩
  · omega
  · contradiction
  have arg : u.plan.key 1 = 1 := by
    rcases b with h | ⟨armed,_⟩ | ⟨⟨_,back⟩,_⟩
    · omega
    · simp [guarded,comparison,nonempty,test,prop,y,lit,quantity,threshold,Cases.zero] at armed
      exact armed.symm
    · omega
  have slot : u.plan.key 0 = 0 := by
    simp [group,middle,pair,arg,List.lookup,passing,x] at pass
    exact pass.symm
  exact ⟨slot,arg,tied,helper,before⟩

#print axioms admitted
#print axioms found
#print axioms edge
#print axioms inside
#print axioms branches
#print axioms forced
end Required
end Synthesis
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
