import EchoTurnRun

open Makoto.S1 Schema Raw Full Goal HostLive.StaticFlow.Worker.Turn
set_option autoImplicit false

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected Core input"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoReceive.decode bs | failCase "Core bytes"
  unless verify bs do failCase "worker check"
  let some f := p.fns[7]? | failCase "worker"
  for i in [20,21] do
    let some d := f.locals[i]? | failCase "range destination"
    for changed in [{d with ty := .Int .I64}, {d with ghost := true}] do
      let g := {f with locals := f.locals.set i changed}
      if recognize {p with fns := p.fns.set 7 g} then failCase "invalid range destination"
  IO.println "Echo outer loop, both wrong types and both ghost range destinations rejected"
