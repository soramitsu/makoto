import EchoInnerCheck

open Makoto.S1 Schema Raw Full Goal HostLive.StaticFlow.Worker.Inner
set_option autoImplicit false

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [path] := args | failCase "expected Core input"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoReceive.decode bs | failCase "decoding"
  unless verify p do failCase "combined check"
  if verify {p with types := []} then failCase "missing progress record"
  for i in [5,6,7,20] do
    let some g := p.fns[i]? | failCase "missing function"
    if verify {p with fns := p.fns.set i {g with locals := []}} then failCase "missing locals"
  let some send := p.fns[5]? | failCase "sender"
  if verify {p with fns := p.fns.set 5 {send with requires := []}} then failCase "missing precondition"
  if verifyBytes (bs ++ [32]) then failCase "changed bytes"
  IO.println "Echo inner loop, 4 missing local tables, missing progress, sender preconditions and changed bytes rejected"
