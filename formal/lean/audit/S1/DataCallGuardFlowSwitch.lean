import DataCallGuardFlowLoop

/-! Account for all pattern bindings before inspecting any arm.
    A fact passes the join only if it survived every arm. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {routes : Routes} {p : Program} {fid site i j k h : Nat} {u v : Pairs} {mark : Mark}
    {positive flag : Bool} {span : Span} {l : Loop} {x : Stmt} {yes no rest block : Block}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {g : Func}

open Facts (prune)

structure Choices (p : Program) (fid : Nat) (routes : Routes) (u : Pairs)
    (arms : List SwitchArm) where
  out : Pairs
  rows : List Site
  valid : ∀ [Meaning], Scan.declarations p → Yields p (fun sites =>
    ∀ arm ∈ arms, ∃ a, Code p sites fid routes u none arm.body a ∧ out ⊆ a) rows

def consChoice {arm : SwitchArm} {arms : List SwitchArm}
    (step : Plan p fid routes u none arm.body) (later : Choices p fid routes u arms) :
    Choices p fid routes u (arm::arms) :=
  ⟨common step.out later.out,step.rows ++ later.rows,by
    intro meaning decl
    apply append (step.valid decl) (later.valid decl)
    intro sites first rest
    refine List.forall_mem_cons.mpr ⟨⟨_,first,(agreed _ _).1⟩,?_⟩
    intro other hit
    obtain ⟨a,code,sub⟩ := rest other hit
    exact ⟨a,code,List.Subset.trans (agreed _ _).2 sub⟩⟩

def choices (visit : Walker p fid) (routes : Routes) (u : Pairs) :
    (arms : List SwitchArm) → Option (Choices p fid routes u arms)
  | [] => some ⟨u,[],by intros; exact ⟨by simp,by simp⟩⟩
  | arm::arms => do
    let first ← visit routes u none arm.body
    let later ← choices visit routes u arms
    return consChoice first later

def switchPlan {o : Operand} {arms : List SwitchArm}
    (all : Choices p fid routes (prune (touched (.Switch o arms)) u) arms)
    (next : Plan p fid routes all.out none rest) :
    Plan p fid routes u none (⟨.Switch o arms,site,span⟩::rest) :=
  ⟨next.out,all.rows ++ next.rows,by
    intro meaning decl
    apply append (all.valid decl) (next.valid decl)
    intro sites branches tail
    exact .dispatch (fun arm h => (branches arm h).choose)
      (fun arm h => (branches arm h).choose_spec.1)
      (fun arm h => (branches arm h).choose_spec.2) tail⟩

#print axioms Choices.valid
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
