import HostEchoEntrants

open Makoto.S1 Raw Full Goal HostLive.StaticFlow HostReserve.VC.Package.Echo
set_option autoImplicit false
set_option maxRecDepth 8192

def main (paths : List String) : IO Unit := do
  let [file] := paths | throw (IO.userError "expected echo/core.json")
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoModel.decode bs | throw (IO.userError "Echo Core")
  unless Entrants.check p && ordinary.length == 13 do throw (IO.userError "entry declarations")
  for i in ordinary do
    let some f := p.fns[i]? | throw (IO.userError "absent declaration")
    let vs := Entrants.args i
    unless (Calls.prepare p f vs).isSome do throw (IO.userError s!"entry {i}")
    if (Calls.prepare p f (unit :: vs)).isSome then throw (IO.userError "extra argument")
    let edit := {f with params := ⟨0,.Value⟩ :: f.params}
    if Entrants.test {p with fns := p.fns.set i edit} i then
      throw (IO.userError s!"changed arity {i}")
  for i in [7,14] do
    let some f := p.fns[i]? | throw (IO.userError "shared caller")
    let data := [number 1 .I64,number 2 .U64,number 3 .U64,number 4 .U64]
    if (Calls.prepare p f data).isSome || Entrants.ordinaryInput p f data then
      throw (IO.userError "scalar handle")
  unless StatsRefinement.accepts p 2 (EchoLock.stats 3 2) &&
      !(StatsRefinement.accepts p 2 (EchoLock.stats 2 3)) do
    throw (IO.userError "ordered input")
  IO.println "Echo admitted 13 ordinary entries and rejected 13 surplus arguments, 13 arity changes, 2 scalar handle inputs and 1 reversed counter pair."
