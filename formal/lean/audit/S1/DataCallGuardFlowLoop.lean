import DataCallGuardFlowPlans

/-! Start a loop with the incoming facts and remove any missing
    on return to the head. Rescan with fewer assumptions. Only rows
    from the final, inductive pass are eligible for discharge. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {routes : Routes} {p : Program} {fid site i j k h : Nat} {u v : Pairs} {mark : Mark}
    {positive flag : Bool} {span : Span} {l : Loop} {x : Stmt} {yes no rest block : Block}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {g : Func}

open Facts (prune)

abbrev Walker (p : Program) (fid : Nat) :=
  (routes : Routes) → (u : Pairs) → (mark : Mark) → (block : Block) → Option (Plan p fid routes u mark block)

def narrow (visit : Walker p fid) (l : Loop) (flag : Bool) (span : Span)
    (rest : Block) (u : Pairs) (safe : reads l.cond = true) :
    Nat → (v : Pairs) → v ⊆ u → Option (Plan p fid routes u none
      (⟨.While l.head l.cond l.invariants l.decreases l.body flag,l.site,span⟩::rest))
  | 0,_,_ => none
  | n+1,v,initial => do
    let head ← visit (([],[])::routes) v none l.head
    let body ← visit ((v,head.out)::routes) head.out none l.body
    if back : v ⊆ body.out then
      let tail ← visit routes head.out none rest
      return cycle initial safe head body back tail
    else
      narrow visit l flag span rest u safe n (common v body.out)
        (fun _ hit => initial ((agreed v body.out).1 hit))

def comparePlan (visit : Walker p fid) (u : Pairs) (h i j site : Nat) (span : Span)
    (positive : Bool) (rest : Block) :
    Option (Plan p fid routes u none (⟨compare h i j positive,site,span⟩::rest)) := do
  let next := prune (touched (compare h i j positive)) u
  if ok : i ≠ h ∧ j ≠ h then
    if let some tail := visit routes next (some (i,j,h,positive)) rest then
      return record ok.1 ok.2 tail
  let tail ← visit routes next none rest
  return ordinary rfl tail

def callPlan (visit : Walker p fid) (u : Pairs) (dst : Option Nat) (k : Nat)
    (xs : List Arg) (gs : List Spec) (site : Nat) (span : Span) (rest : Block) :
    Option (Plan p fid routes u none (⟨.Call dst (.Fn k) xs gs,site,span⟩::rest)) := do
  match target : p.fns[k]? with
  | none => none
  | some _ =>
    match made : emit p fid (extra p fid u) ⟨.Call dst (.Fn k) xs gs,site,span⟩ with
    | none => none
    | some _ => do
      let tail ← visit routes (prune (dst.toList ++ xs.flatMap claimed) u) none rest
      return invoke target made tail

end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
