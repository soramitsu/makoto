import DataCallGuardFlowJoin

/-! Plans for branches, loops and direct calls. Question lists use
    statement order even on the false side of an equality comparison. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {routes : Routes} {p : Program} {fid site i j k h : Nat} {u v : Pairs} {mark : Mark}
    {positive flag : Bool} {span : Span} {l : Loop} {x : Stmt} {yes no rest block : Block}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {g : Func}

open Facts (prune)

def plainBranch (left : Plan p fid routes u none yes) (right : Plan p fid routes u none no)
    (tail : Plan p fid routes (common left.out right.out) none rest) :
    Plan p fid routes u none (⟨.If (.Copy h) yes no,site,span⟩::rest) :=
  ⟨tail.out,left.rows ++ right.rows ++ tail.rows,by
    intro meaning decl
    exact triple (left.valid decl) (right.valid decl) (tail.valid decl)
      fun _ a b => Code.choose a b (agreed _ _)⟩

def guardedBranch (left : Plan p fid routes (learnAt u i j positive) none yes)
    (right : Plan p fid routes (learnAt u i j (!positive)) none no)
    (tail : Plan p fid routes (common left.out right.out) none rest) :
    Plan p fid routes u (some (i,j,h,positive)) (⟨.If (.Copy h) yes no,site,span⟩::rest) :=
  ⟨tail.out,left.rows ++ right.rows ++ tail.rows,by
    intro meaning decl
    exact triple (left.valid decl) (right.valid decl) (tail.valid decl)
      fun _ a b => Code.split a b (agreed _ _)⟩

def cycle (initial : v ⊆ u) (safe : reads l.cond = true)
    (head : Plan p fid (([],[])::routes) v none l.head) (body : Plan p fid ((v,head.out)::routes) head.out none l.body)
    (back : v ⊆ body.out) (tail : Plan p fid routes head.out none rest) :
    Plan p fid routes u none
      (⟨.While l.head l.cond l.invariants l.decreases l.body flag,l.site,span⟩::rest) :=
  ⟨tail.out,head.rows ++ body.rows ++ tail.rows,by
    intro meaning decl
    exact triple (head.valid decl) (body.valid decl) (tail.valid decl)
      fun _ a b => Code.repeatLoop initial safe a b back⟩

def invoke {rows : List Site} (target : p.fns[k]? = some g)
    (made : emit p fid (extra p fid u) ⟨.Call dst (.Fn k) xs gs,site,span⟩ = some rows)
    (tail : Plan p fid routes (prune (dst.toList ++ xs.flatMap claimed) u) none rest) :
    Plan p fid routes u none (⟨.Call dst (.Fn k) xs gs,site,span⟩::rest) :=
  ⟨tail.out,rows ++ tail.rows,by
    intro meaning decl
    exact append (yielded decl made) (tail.valid decl) (fun _ => Code.direct target)⟩

def empty : Plan p fid routes u none [] :=
  ⟨u,[],by intros; exact ⟨fun _ _ => .nil,by simp⟩⟩

def exitPlan {o : Option Operand} : Plan p fid routes u none (⟨.Return o,site,span⟩::rest) :=
  ⟨[],[],by intros; exact ⟨fun _ _ => .ret,by simp⟩⟩

end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
