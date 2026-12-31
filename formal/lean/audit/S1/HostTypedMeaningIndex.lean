import HostTypedMeaningRange

/-! Workspace's index guard comes from its actual requires clause.
    The compiler has introduced three Let binders for the comparison
    chain. Check every reference, as well as the separate upper bound. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

private def links : Spec → Bool
  | ⟨.Binary .And
      ⟨.Binary .Le ⟨.Bound 0,.MathInt,_⟩ ⟨.Bound 1,.MathInt,_⟩,.Bool,_⟩
      ⟨.Binary .Lt ⟨.Bound 1,.MathInt,_⟩ ⟨.Bound 2,.MathInt,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

private def indices : Spec → Bool
  | ⟨.Let ⟨0,"chain",.MathInt,none⟩ ⟨.Int "0",.MathInt,_⟩
      ⟨.Let ⟨1,"chain",.MathInt,none⟩ ⟨.Local 1,.MathInt,_⟩
        ⟨.Let ⟨2,"chain",.MathInt,none⟩
          ⟨.SeqLen ⟨.Local 0,.Seq (.Int .U8),_⟩,.MathInt,_⟩
          body,.Bool,_⟩,.Bool,_⟩,.Bool,_⟩ => links body
  | _ => false

def requiresTotal : Spec → Bool
  | ⟨.Binary .And chain
      ⟨.Binary .Lt ⟨.Local 1,.MathInt,_⟩ ⟨.Int "8",.MathInt,_⟩,.Bool,_⟩,.Bool,_⟩ => indices chain
  | _ => false

def workspace (p : Program) : Bool :=
  WorkspaceModel.recognized p &&
    match p.specFns with
    | [f,g] =>
      match f.locals,g.locals,g.requires,g.decreases with
      | [⟨_,.Int .U8,false,false,_⟩,⟨_,.Int .U8,false,false,_⟩],
        [⟨_,.Seq (.Int .U8),false,false,_⟩,⟨_,.MathInt,false,false,_⟩],
        [c],[⟨.Local 1,.MathInt,_⟩] =>
          !f.recursive && f.requires.isEmpty && f.decreases.isEmpty &&
          g.recursive && requiresTotal c.prop
      | _,_,_,_ => false
    | _ => false

variable {p : Program} {g : SpecFn} {e : Spec}

theorem indexGuard [Meaning] (params : g.params = [0,1])
    (checked : requiresTotal e = true) (xs : List Int) (i : Int) :
    (mean p (.given g [row xs,.int i]) e).yes ↔
      ((0 ≤ i ∧ i < Makoto.Seq.len xs) ∧ i < 8) := by
  unfold requiresTotal at checked
  split at checked <;> try contradiction
  unfold indices at checked
  split at checked <;> try contradiction
  unfold links at checked
  split at checked <;> try contradiction
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  have eight : "8".toInt? = some 8 := Int.toInt?_repr 8
  simp [mean,meanBinary,compared,intOp,judgedYes,zero,eight,View.given,params,
    View.bind,row,Makoto.Seq.len,List.lookup_cons]

theorem workspaceDomain (ok : workspace p = true) :
    ∃ g c, p.specFns[1]? = some g ∧ g.recursive = true ∧ g.requires = [c] ∧
      ∀ (m : Meaning) xs i, Inside xs i ↔
        BytesOK xs ∧ (@mean m p (.given g [row xs,.int i]) c.prop).yes := by
  obtain ⟨defs,other⟩ := Bool.and_eq_true_iff.mp ok
  unfold WorkspaceModel.recognized at defs
  split at defs <;> try contradiction
  rename_i f g table
  simp only [Bool.and_eq_true,decide_eq_true_eq] at defs
  obtain ⟨⟨⟨_,_,params,_⟩,_⟩,_⟩ := defs
  rw [table] at other
  dsimp only at other
  split at other <;> try contradiction
  rename_i _ _ hs _
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp other
  refine ⟨g,_,by simp [table],(Bool.and_eq_true_iff.mp a).2,hs,?_⟩
  intro m xs i
  exact and_congr_right fun _ => (@indexGuard p g _ m params b xs i).symm

#print axioms indexGuard
#print axioms workspaceDomain
end Makoto.S1.Raw.Full.Goal.WindowsMeaning
