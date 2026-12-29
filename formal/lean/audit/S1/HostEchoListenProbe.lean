import HostEchoListenContract

/-! Exercise the exact driver and tick boundaries on the decoded parent.
    Also retain the ordinary driver's refusal on a successful listen. -/
open Makoto.S1 Raw Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo failed listen " ++ why))

private def returns (p : Schema.Program) (fd : Int) (positive : Bool) : IO Unit := do
  let rs : Listen.Tape := fun i a =>
    if i < 3 then inputsAt fd i a else inputsAt 1 i a
  let bits : Heap.Oracle := fun _ => positive
  for (steps,fuel) in [(27,29),(27,64),(64,29),(64,64)] do
    let a := HostReserve.VC.actual (Listen.input steps fuel 12) bits rs
    let .success out := HostReserve.enter p a | bad "funded execution"
    unless out.state.ticks == 27 && out.choices.length == 29 &&
        out.memory.next == 12 && out.memory.stock.length == fuel &&
        out.memory.host.world.history.length == 3 && out.value == number 1 .U8 do bad "return"

def main (files : List String) : IO Unit := do
  let [file] := files | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,r) := Listen.check bs (-2) | bad "check"
  unless r.log.length == 3 && r.length == 29 && r.state.ticks == 27 do bad "trace"
  for (idx,ticks,cost) in [(8,8,9),(9,8,9),(10,27,29)] do
    let a := {Listen.reference (-2) with fid := idx,budget := Listen.budget ticks,fuel := cost}
    let some row := Listen.inspectEntry p a | bad "nonallocating entry"
    let some f := p.fns[idx]? | bad "entry declaration"
    let .success out := HostReserve.enter p a | bad "entry result"
    unless f.params.isEmpty && f.requires.isEmpty && f.ensures.isEmpty &&
        row.length == cost && out.value == row.value && out.state.ticks == ticks do
      bad "entry mismatch"
    let short := {a with fuel := cost-1}
    let wrong := {a with budget := Listen.budget (ticks+1)}
    if (Listen.inspectEntry p short).isSome || (Listen.inspectEntry p wrong).isSome then
      bad "incorrect entry threshold"
  for fd in [-4095,-2,-1] do
    unless (Listen.inspect p fd).isSome do bad "valid status"
    returns p fd true
    returns p fd false
  let run := fun ticks fuel =>
    HostReserve.enter p (HostReserve.VC.actual (Listen.input ticks fuel 0) grant (inputsAt (-2)))
  for ticks in [:27] do
    let .rejected .limit _ cost := run ticks 29 | bad "short tick budget"
    unless cost == ticks+1 do bad "wrong tick charge"
  for fuel in [:29] do
    let .rejected .limit .. := run 27 fuel | bad "short driver budget"
  for fd in [-4096,0,1] do
    if (Listen.inspect p fd).isSome then bad "error status substitution"
  let .rejected .invalid 12 29 := HostReserve.enter p request | bad "missing mutex rejection"
  let some f := p.fns[10]? | bad "missing main"
  let some body := f.body | bad "missing body"
  let some head := body[4]? | bad "missing listen"
  let missing := {f with body := some (body.set 4 {head with kind := .Unreachable})}
  for edit in [{p with entry := none},{p with fns := p.fns.set 10 missing},
      {p with fns := p.fns.set 10 {f with body := none}}] do
    if (Listen.inspect edit (-2)).isSome then bad "altered entry"
  IO.println "Echo checked nonallocating paths for entries 8, 9 and 10 and rejected 6 threshold edits."
  IO.println "Echo failed listen checked 24 returns with two EnvGet calls, Listen and exit code 1."
  IO.println "Echo failed listen rejected 27 short step budgets, 29 short fuel budgets, 3 status changes and 3 entry edits."
  IO.println "Echo successful listen retained the ordinary mutex rejection at site 12, tick 29."
