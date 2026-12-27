import HostFlowSelection
import HostReadyInputs

/-! Start from all bodies and discard failures until stable. The search
    only proposes indices. Recheck the entire list with selection before
    measuring its host and ordinary call sites. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples
set_option autoImplicit false
set_option maxRecDepth 8192

private def stable (p : Schema.Program) : Nat → List Nat → Option (List Nat)
  | 0,_ => none
  | n+1,ids =>
    let next := ids.filter fun i => p.fns[i]?.any fun f => StaticFlow.accepts p f ids.contains
    if next == ids then some next else stable p n next

private def fullName (f : Func) : String := s!"{f.name.modName}::{f.name.name}"

private abbrev Edge := Nat × Nat × Nat × String × Option Schema.HostOp

private def direct (p : Schema.Program) (slots : List Nat) (f g : Func) (j : Nat) : IO Unit := do
  let label := s!"{p.package} {fullName f} to {fullName g}"
  let less := slots.erase j
  unless slots.contains j && !less.isEmpty && !StaticFlow.accepts p f less.contains &&
      !StaticFlow.selection p less do failCase s!"missing dependency {label}"
  let replace := fun (h : Func) => {p with fns := p.fns.set j h}
  let wrong := match g.params[0]? with
    | some q => {g with params := g.params.set 0 {q with mode := .RefMut}}
    | none => {g with ret := Schema.Ty.Unit}
  for h in [{g with body := none}, {g with intrinsic := some .Println},
      wrong] do
    let bad := replace h
    if StaticFlow.accepts bad f slots.contains || StaticFlow.selection bad slots then
      failCase s!"invalid target {label}"
  -- This change leaves the caller's argument check intact. Only rechecking
  -- the callee detects that the body falls through.
  let broken := replace {g with body := some []}
  unless StaticFlow.accepts broken f slots.contains && !StaticFlow.selection broken slots do
    failCase s!"unchecked callee {label}"
  IO.println s!"direct {label}, rejected 5 changes"

/-- Check that each extra body still depends on the real request. -/
private def altered (p : Schema.Program) (slots : List Nat) (f : Func) (i : Nat) (code : Block) :
    IO Unit := do
  let reject := fun (bad : Func) => do
    let q := {p with fns := p.fns.set i bad}
    if StaticFlow.accepts q bad slots.contains || StaticFlow.selection q slots then
      failCase s!"changed call in {fullName f}"
  let edit := fun (site : Nat) (arg : Arg) => {f with body := some (code.map fun x =>
    match x.kind with
    | .Call dst target _ gs => if x.site == site then {x with kind := .Call dst target [arg] gs} else x
    | _ => x)}
  match p.package,i with
  | "gate",6 =>
    reject {f with effects := []}
    reject (edit 2 (.Value (.Const (.Bytes [256]))))
  | "echo",8 | "echo",9 =>
    reject (edit 12 (.Mut ⟨0,[.Range 7 8]⟩))
    reject (edit 12 (.Shared ⟨0,[.Range 8 7]⟩))
    reject {f with body := some (code.filter (·.site != 11))}
  | "echo",11 | "echo",19 =>
    reject (edit 0 (.Const p.consts.length))
    reject (edit 0 (.Value (.Const (.Bytes [49]))))
  | _,_ => pure ()

private def inspect (path name : String) (count sites : Nat) (expected : List (Nat × String))
    (calls : List Edge) : IO Unit := do
  let p ← Samples.program path
  unless p.package == name do failCase s!"expected {name}"
  let ids := p.fns.zipIdx.filterMap fun (f,i) => if f.body.isSome then some i else none
  unless ids == List.range' 5 count do failCase s!"body indices {name}"
  let some slots := stable p (ids.length+1) ids | failCase s!"search budget {name}"
  unless StaticFlow.selection p slots do failCase s!"selection {name}"
  if StaticFlow.selection p [] || StaticFlow.selection p (p.fns.length::slots) then
    failCase s!"empty or out-of-range {name}"
  let mut found := []
  let mut edges := []
  let mut seen := 0
  let mut covered := 0
  for i in ids do
    let some f := p.fns[i]? | failCase "body slot"
    let some code := f.body | failCase "missing body"
    let xs := gather code
    let n := (xs.filter fun x => Machine.marked p x.kind).length
    seen := seen + n
    let label := s!"{name} {i} {fullName f} [{n}]"
    unless slots.contains i do
      if StaticFlow.selection p (i::slots) then failCase s!"unexpected extension {label}"
      let why := if !Calls.declared p f then "declaration" else
        if StaticFlow.accepts p f ids.contains then "removed dependency" else "body"
      IO.println s!"refuse {label} {why}"
      continue
    found := found ++ [(i,fullName f)]
    covered := covered + n
    altered p slots f i code
    let mut localCalls := []
    for x in xs do
      let .Call dst (.Fn j) args gs := x.kind | continue
      let some g := p.fns[j]? | failCase s!"missing callee {label}"
      let op := match g.intrinsic with | some (.Host o) => some o | _ => none
      edges := edges ++ [(i,x.site,j,fullName g,op)]
      if op.isNone && (Calls.printSite p dst j args gs).isNone && !localCalls.contains j then
        localCalls := j :: localCalls
        direct p slots f g j
    unless StaticFlow.function p f == localCalls.isEmpty do failCase s!"baseline drift {label}"
    IO.println s!"pass {label}"
  unless found == expected && edges == calls && seen == sites do failCase s!"coverage {name}"
  IO.println s!"{name} {slots.length}/{count} functions {covered}/{seen} host sites"

def main (paths : List String) : IO Unit := do
  let [gate,files,echo,tls,crypto] := paths | failCase "expected Gate, Files, Echo, TLS and Crypto"
  inspect gate "gate" 4 1 [(5,"main::draw"),(6,"main::main"),(7,"main::nothing_to_test_without_the_host"),
    (8,"selection::accepts")] [(5,2,9,"@builtin::os_random",some .Random),
      (5,8,8,"selection::accepts",none),(6,0,5,"main::draw",none),
      (6,2,3,"@builtin::print_str",none),(6,3,4,"@builtin::println",none)]
  inspect files "files" 3 10 [(5,"main::expected"),(6,"main::files")]
    [(6,0,14,"@builtin::os_tempfile",some .Temporary),(6,8,16,"@builtin::os_write",some .Write),
     (6,11,11,"@builtin::os_read_at",some .ReadAt),(6,15,9,"@builtin::os_close",some .Close),
     (6,30,5,"main::expected",none)]
  let ports := fun (i : Nat) (sites : List Nat) =>
    sites.map fun n => (i,n,17,"echo::parse_port",(none : Option Schema.HostOp))
  inspect echo "echo" 16 9 [(5,"main::send_all"),(6,"main::shift"),(8,"main::listen_port"),
    (9,"main::connection_limit"),(11,"main::parses_ports"),(15,"echo::empty_stats"),
    (16,"echo::record"),(17,"echo::parse_port"),(19,"echo::port_boundaries"),(20,"lines::frame")]
    ([(5,4,30,"@builtin::os_send",some .Send),(8,1,26,"@builtin::os_env_get",some .EnvGet)] ++
     ports 8 [12] ++ [(9,1,26,"@builtin::os_env_get",some .EnvGet)] ++ ports 9 [12] ++
     ports 11 [0,2] ++ ports 19 [0,2,4,7,9,11,13,16,18,20,23,25,27,29,32,34,36,38,40])
  inspect tls "tls" 5 34 [(5,"main::credential_size"),(6,"main::credential")]
    [(6,0,13,"@builtin::os_env_get",some .EnvGet),(6,3,5,"main::credential_size",none)]
  inspect crypto "crypto" 4 3 [(7,"main::sign_prefix")] [(7,0,10,"@builtin::os_bls_sign",some .BlsSign)]
