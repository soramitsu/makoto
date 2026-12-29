import DataCallGuardFlowSwitch

/-! A bounded traversal of each function. Unsupported control flow
    and traversal exhaustion fail the complete scan. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {routes : Routes} {p : Program} {fid site i j k h : Nat} {u v : Pairs} {mark : Mark}
    {positive flag : Bool} {span : Span} {l : Loop} {x : Stmt} {yes no rest block : Block}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {g : Func}

open Facts (prune)

def stepPlan (visit : Walker p fid) (routes : Routes) (u : Pairs) :
    (mark : Mark) → (x : Stmt) → (rest : Block) → Option (Plan p fid routes u mark (x::rest))
  | some (i,j,h,positive),⟨.If (.Copy k) yes no,_,_⟩,rest => do
    if eq : h = k then
      let left ← visit routes (learnAt u i j positive) none yes
      let right ← visit routes (learnAt u i j (!positive)) none no
      let tail ← visit routes (common left.out right.out) none rest
      return eq.symm ▸ guardedBranch left right tail
    else none
  | some _,_,_ => none
  | none,⟨.If (.Copy _) yes no,_,_⟩,rest => do
    let left ← visit routes u none yes
    let right ← visit routes u none no
    let tail ← visit routes (common left.out right.out) none rest
    return plainBranch left right tail
  | none,⟨.Let h (.Binary .Ne (.Copy i) (.Copy j)),site,span⟩,rest =>
    comparePlan visit u h i j site span true rest
  | none,⟨.Let h (.Binary .Eq (.Copy i) (.Copy j)),site,span⟩,rest =>
    comparePlan visit u h i j site span false rest
  | none,⟨.Call dst (.Fn k) xs gs,site,span⟩,rest =>
    callPlan visit u dst k xs gs site span rest
  | none,⟨.While head operand inv dec body flag,site,span⟩,rest =>
    if safe : reads operand = true then
      narrow visit ⟨site,head,operand,inv,dec,body⟩ flag span rest u safe (u.length+1) u (fun _ h => h)
    else none
  | none,⟨.Switch o arms,_,_⟩,rest => do
    let all ← choices visit routes (prune (touched (.Switch o arms)) u) arms
    let tail ← visit routes all.out none rest
    return switchPlan all tail
  | none,⟨.Break depth,_,_⟩,_ =>
    if ok : allows routes depth true u = true then
      some ⟨u,[],by intros; exact ⟨fun _ _ => .stop ok,by simp⟩⟩
    else none
  | none,⟨.Continue depth,_,_⟩,_ =>
    if ok : allows routes depth false u = true then
      some ⟨u,[],by intros; exact ⟨fun _ _ => .again ok,by simp⟩⟩
    else none
  | none,⟨.Return _,_,_⟩,_ => some exitPlan
  | none,x,rest => do
    if basic : localOnly x.kind = true then
      let tail ← visit routes (prune (touched x.kind) u) none rest
      return ordinary basic tail
    else none

def walk (p : Program) (fid : Nat) : Nat → Walker p fid
  | _,_,_,none,[] => some empty
  | _,_,_,some _,[] => none
  | 0,_,_,_,_::_ => none
  | n+1,routes,u,flag,x::rest => stepPlan (walk p fid n) routes u flag x rest

def scan (p : Program) (depth : Nat) : Option (List Site) :=
  each (fun g => (walk p g.2 depth [] [] none (g.1.body.getD [])).map Plan.rows) p.fns.zipIdx

theorem scanned [Meaning] {n : Nat} {rows : List Site}
    (decl : Scan.declarations p) (ran : scan p n = some rows) :
    Yields p (All p) rows := by
  have all := every (spec := fun (g : Func × Nat) sites =>
    ∃ out, Code p sites g.2 [] [] none (g.1.body.getD []) out) (by
      intro g ys done
      obtain ⟨plan,_,rfl⟩ := Option.map_eq_some_iff.mp done
      have proof := plan.valid decl
      exact ⟨fun sites sub => ⟨_,proof.covers sites sub⟩,proof.checked⟩) ran
  refine ⟨?_,all.checked⟩
  intro sites part i f code here body
  have ok := all.covers sites part (f,i) (List.mem_zipIdx_iff_getElem?.mpr here)
  simpa only [body,Option.getD_some] using ok

#print axioms scanned
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
