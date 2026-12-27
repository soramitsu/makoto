import EchoProgramRelease
import HostReadyInputs

open Makoto.S1 Schema Raw.Full Goal HostLive HostLive.Samples StaticFlow EchoProgram
set_option autoImplicit false

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := WindowRows.decode bytes | failCase "canonical Echo"
  unless release bytes do failCase "combined program certificate"
  for (i,_) in counts do
    let some f := p.fns[i]? | failCase "missing declaration"
    if shape {p with fns := p.fns.set i {f with body := none}} then
      failCase s!"accepted missing body {i}"
    if shape {p with fns := p.fns ++ [f]} then failCase s!"accepted extra body {i}"
  if shape {p with entry := some 14} then failCase "wrong entry"
  if EchoDeclarations.verify {p with examples := []} then failCase "empty example table"
  if release (bytes ++ [32]) then failCase "noncanonical input"
  IO.println s!"Echo {counts.length} bodies, 189 function, 4 specification, 40 example questions. Rejected {counts.length} missing bodies, {counts.length} extra bodies, wrong entry, omitted examples and trailing byte."
