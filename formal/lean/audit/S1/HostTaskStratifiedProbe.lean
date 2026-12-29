import HostTaskProgram

/-! Decode each input through the ordinary complete reader. Exercise
    nested unsupported recursion, invalid targets and lost effects
    independently on the Echo graph. -/
open Makoto.S1 Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Task level " ++ msg))

private def replace (p : Schema.Program) (i : Nat) (edit : Func → Func) : Schema.Program :=
  {p with fns := p.fns.modify i edit}

private def nested (f : Func) (kind : StmtKind) : Func :=
  let stmt := fun k site => Stmt.mk k site f.span
  let inner := stmt (.Switch (.Copy 0) [⟨.Wildcard,[stmt kind 102]⟩]) 101
  let loop := stmt (.While [inner] (.Copy 0) [] [] [] false) 100
  {f with body := some [stmt (.If (.Copy 0) [] [loop]) 99]}

private def controls (p : Schema.Program) : IO Unit := do
  let caller := fun j => StmtKind.Call none (.Fn j) [] []
  let self := replace p 10 fun f => nested f (caller 10)
  let indirect := replace p 13 fun f => nested {f with effects := [.Net,.Thread]} (caller 7)
  let noFn := replace p 10 fun f => nested f (caller p.fns.length)
  let worker := StmtKind.Spawn 0 14 []
  let spawning := fun effects => replace p 10 fun f => nested {f with effects} worker
  let noThread := spawning [.Net,.Alloc]
  let noCharge := spawning [.Net,.Thread]
  unless stratified (spawning [.Net,.Thread,.Alloc]) do bad "permitted spawn"
  let noNet := replace p 14 fun f => {f with effects := [.Thread]}
  let noRead := replace p 29 fun f => {f with effects := []}
  let noLock := replace p 7 fun f => nested {f with effects := []} (.WithLock none ⟨0,[]⟩ 13 [])
  let noAlloc := replace p 33 fun f => {f with effects := []}
  unless review self == .recursion && review indirect == .recursion do bad "cycle"
  unless review noFn == .missingDeclaration && !stratified noFn do bad "callee"
  unless stratified self && stratified indirect do bad "ordinary recursion rejected"
  let some parent := p.fns[10]? | bad "missing parent"
  let recursive := replace p 10 fun f => nested f (.Spawn 0 10 [])
  let returnEdge := replace p 14 fun f => nested {f with effects := parent.effects} (caller 10)
  for cyclic in [recursive,returnEdge] do
    unless declarations cyclic && permissions cyclic && !fits cyclic (tier cyclic) &&
        !stratified cyclic do bad "worker cycle accepted"
  for change in [noThread,noNet,noRead,noLock,noAlloc,noCharge] do
    unless review change == .missingEffect && !stratified change do bad "effect"
  let some callback := p.fns[13]? | bad "no lock body"
  let withHelper := fun diverges =>
    let extra := {callback with mayDiverge := diverges}
    replace {p with fns := p.fns ++ [extra]} 13 fun f => nested f (caller p.fns.length)
  let locked := replace p 10 fun f => nested f (.WithLock none ⟨0,[]⟩ 13 [])
  let total := withHelper false
  let lost := withHelper true
  let partialBody := replace locked 13 fun f => {f with mayDiverge := true}
  let blocked := replace p 13 fun f => {f with effects := [.Thread]}
  let indirectLock := replace p 13 fun f => nested f (.WithLock none ⟨0,[]⟩ 13 [])
  let noWorker := replace p 10 fun f => nested f (.Spawn 0 0 [])
  unless Callback.inspect locked && Callback.inspect total && stratified total do
    bad "legal callback"
  for change in [partialBody,blocked,lost,noWorker] do
    unless stratified change && !Callback.inspect change do bad "disallowed body"
  unless !Callback.inspect indirectLock do bad "recursive lock"
  let some f := p.fns[10]? | bad "parent"
  unless (edges f).any (fun d => d.kind == .spawn && d.target == 14) &&
      level p 10 > level p 14 && level p 14 > level p 7 && level p 7 > level p 13 do
    bad "checked graph"
  let b : Raw.Budget := ⟨64,3⟩
  unless rates p b 10 > b.steps * (rates p b 14 + 1) do bad "price"

def main (files : List String) : IO Unit := do
  let mut accepted := 0
  let mut names := []
  let mut allEdges := 0
  let mut locks := 0
  let mut total := 0
  let mut services := []
  let mut links := 0
  for file in files do
    let bs := (← IO.FS.readBinFile file).data.toList
    let some p := EchoLock.decode bs | bad s!"decode {file}"
    unless Callback.inspect p do bad s!"callback rules for {p.package}"
    for f in p.fns do
      if f.body.isSome then
        if f.mayDiverge then
          services := (p.package,f.name.name) :: services
        else total := total + 1
      locks := locks + ((edges f).filter (·.kind == .lock)).length
    unless stratified p do bad s!"spawn levels for {p.package}"
    allEdges := allEdges + (p.fns.map (fun f => (edges f).length)).sum
    if names.contains p.package then bad "duplicate"
    names := p.package :: names
    if p.package == "workspace" then
      unless review p == .recursion do bad "recursion"
    else
      unless review p == .accepted do bad s!"expected level check for {p.package}"
      accepted := accepted+1
      links := links + (p.fns.map (fun f => (edges f).length)).sum
      if p.package == "echo" then controls p
  let expected := ["codec","crypto","divrem","echo","files","fill","gate","ledger",
    "mask","octet","pair","search","tls","transfer","workspace"]
  unless accepted == 14 && links == 251 && names.length == expected.length &&
      expected.all names.contains do bad "input count"
  unless total == 71 && services.length == 3 &&
      [("echo","main"),("gate","draw"),("gate","main")].all services.contains do bad "modes"
  unless allEdges == 255 && locks == 1 do bad s!"{allEdges} edges, {locks} locks"
  IO.println "Task levels checked 251 edges in 14 packages and refused recursive workspace."
  IO.println "Echo levels refused 2 cycles, 1 absent target and 6 missing effects."
  IO.println "Spawn levels checked 255 edges in 15 packages, permitted 2 same-task cycles and refused 2 launch cycles."
  IO.println "Callback rules checked 15 packages and 1 lock site, accepted 2 legal changes and refused 5 invalid changes."
  IO.println "Contract modes checked 71 total bodies and 3 bodies allowed to diverge across 15 packages."
