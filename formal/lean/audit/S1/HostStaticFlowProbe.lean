import HostStaticFlow
import HostReadyInputs

/-! Structural measurements from the decoded function entry, with a
    first refusal location for bodies outside the checked fragment. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples
set_option autoImplicit false
set_option maxRecDepth 8192

private def describe (p : Schema.Program) : StmtKind → String
  | .Call _ (.Fn i) _ _ => match p.fns[i]? with
    | some g => s!"call {g.name.modName}::{g.name.name}"
    | none => "absent callee"
  | .Spawn .. => "spawn"
  | .WithLock .. => "lock"
  | .If .. => "condition"
  | .Switch .. => "switch"
  | .While .. => "loop"
  | .Return .. => "return"
  | .Assign .. => "assignment"
  | .Let .. => "binding"
  | .Ghost .. => "ghost"
  | .BoundsCheck .. => "bounds"
  | .RangeCheck .. => "range"
  | k => s!"statement {k.ctorIdx}"

private def failingRound (p : Schema.Program) (f : Func) (head body : Block) (cond : Schema.Operand)
    (entry : Static.St) : Option Static.St := Id.run do
  let mut pre := entry
  for _ in [:Static.patience f] do
    let some r := Static.round p f (StaticFlow.block p f (fun _ => false) head) cond (StaticFlow.block p f (fun _ => false) body) pre
      | return some pre
    pre := r.back.foldl Static.merge pre
  return none

private def refusal (p : Schema.Program) (f : Func) : Nat → Block → Static.St → String
  | 0,_,_ => "diagnostic limit"
  | _,[],_ => "fallthrough"
  | n+1,x::xs,st => Id.run do
    if let some a := StaticFlow.stmt p f (fun _ => false) x st then
      let some u := a.next | return s!"site {x.site} terminal with suffix"
      return refusal p f n xs u
    let why := s!"site {x.site} {describe p x.kind}"
    unless Calls.gentle f x.kind do return why ++ " (loan)"
    match x.kind with
    | .If c yes no =>
      let some (.Bool,u) := Static.operand p f st c | return why
      if (StaticFlow.block p f (fun _ => false) yes u).isNone then return refusal p f n yes u
      return refusal p f n no u
    | .Switch o arms =>
      let some (t,u) := Static.operand p f st o | return why
      unless Static.exhaustive p t (arms.map (·.pattern)) do return why
      let moved := match o with | .Move _ => true | _ => false
      for arm in arms do
        let some v := Static.arrive p f moved t u arm.pattern | return why
        if (StaticFlow.block p f (fun _ => false) arm.body v).isNone then return refusal p f n arm.body v
      return why
    | .While head cond _ _ body _ =>
      let some pre := failingRound p f head body cond st | return why ++ " (budget)"
      let some h := StaticFlow.block p f (fun _ => false) head pre | return refusal p f n head pre
      unless h.exits.all (fun e => e.2.1 != 0) do return why
      let some a := h.next | return why
      let some (.Bool,u) := Static.operand p f a cond | return why
      return refusal p f n body u
    | _ => return why

/-- Remove write access at the caller's entry while keeping its body. -/
private def noExclusive (p : Schema.Program) (f : Func) (j : Nat) : IO Unit := do
  let some ⟨l,.RefMut⟩ := f.params[j]? | failCase "expected an exclusive parameter"
  let g := {f with params := f.params.set j ⟨l,.Ref⟩}
  if StaticFlow.function p g then failCase s!"accepted shared write in {f.name.name}"

private def signControls (p : Schema.Program) (f : Func) : IO Unit := do
  let some [x,y] := f.body | failCase "expected sign_prefix body"
  let .Call (some 4) (.Fn 10) args [] := x.kind | failCase "expected sign_prefix call"
  let some g := p.fns[10]? | failCase "expected sign_prefix target"
  let some (.Host .BlsSign) := g.intrinsic | failCase "expected BlsSign"
  let edit := fun (xs : List Arg) =>
    {x with kind := .Call (some 4) (.Fn 10) xs []}
  let bad := [
    [edit (args.set 2 (.Value (.Const (.Int "3" .I64)))),y],
    [edit (args.set 5 (.Mut ⟨0,[]⟩)),y],
    [edit (args.take 5),y],
    [y],[x],[x,y,y]]
  for code in bad do
    if StaticFlow.function p {f with body := some code} then
      failCase "accepted changed sign_prefix"
  let q := {p with fns := p.fns.set 10 {g with ret := .Int .U32}}
  if StaticFlow.function q f then failCase "accepted changed host result"
  noExclusive p f 3

private def inspect (path name : String) (count sites : Nat)
    (expected : List (Nat × String)) (calls : List (Nat × Nat × String)) : IO Unit := do
  let p ← Samples.program path
  unless p.package == name do failCase s!"expected {name}"
  let mut ids := []
  let mut passed := []
  let mut seen := 0
  let mut covered := []
  for (f,i) in p.fns.zipIdx do
    let some code := f.body | continue
    let body := gather code
    let hosts := body.filter fun x => Machine.marked p x.kind
    let fn := s!"{f.name.modName}::{f.name.name}"
    let label := s!"{p.package} {i} {fn} [{hosts.length}]"
    ids := ids ++ [i]
    seen := seen + hosts.length
    if StaticFlow.function p f then
      IO.println s!"pass {label}"
      passed := passed ++ [(i,fn)]
      for x in hosts do
        covered := covered ++ [(i,x.site,describe p x.kind)]
      match name,i with
      | "crypto",7 => signControls p f
      | "echo",5 => noExclusive p f 3
      | "echo",6 | "echo",16 => noExclusive p f 0
      | _,_ => pure ()
    else
      let why := if !(Calls.declared p f) then "declaration" else
        match StaticFlow.block p f (fun _ => false) code (Static.begin f) with
        | none => refusal p f (body.length+1) code (Static.begin f)
        | some _ => "unfinished body"
      -- The byte printer is now checked locally. These two callers
      -- reach a direct call before the isolated checker has to stop.
      match name,i with
      | "files",7 => unless why == "site 37 call main::files" do failCase "Files refusal changed"
      | "crypto",5 => unless why == "site 17 call main::sign" do failCase "Crypto refusal changed"
      | _,_ => pure ()
      IO.println s!"refuse {label} {why}"
  unless ids == List.range' 5 count && seen == sites && passed == expected && covered == calls do
    failCase s!"changed flow coverage for {name}"
  IO.println s!"{p.package} {passed.length}/{ids.length} functions {covered.length}/{seen} host sites"

def main (paths : List String) : IO Unit := do
  let [gate,files,echo,tls,crypto] := paths | failCase "expected Gate, Files, Echo, TLS and Crypto"
  inspect gate "gate" 4 1 [(7,"main::nothing_to_test_without_the_host"),(8,"selection::accepts")] []
  inspect files "files" 3 10 [(5,"main::expected")] []
  inspect echo "echo" 16 9 [(5,"main::send_all"),(6,"main::shift"),(15,"echo::empty_stats"),
    (16,"echo::record"),(17,"echo::parse_port"),(20,"lines::frame")] [(5,4,"call @builtin::os_send")]
  inspect tls "tls" 5 34 [(5,"main::credential_size")] []
  inspect crypto "crypto" 4 3 [(7,"main::sign_prefix")] [(7,0,"call @builtin::os_bls_sign")]
  IO.println "rejected 3 Echo and 8 Crypto changes"
