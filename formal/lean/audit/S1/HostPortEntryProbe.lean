import HostPortEntries
import HostReadyInputs

open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Echo"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless PortRows.entriesBytes bs do failCase "Echo entry and question check"
  let some p := WindowRows.decode bs | failCase "missing program"
  let some g := p.fns[5]? | failCase "missing source for a precondition"
  let some clause := g.requires.head? | failCase "missing precondition"
  for (i,ret,wrong) in [(8,IntTy.U16,IntTy.U64),(9,.U64,.U16)] do
    let some f := p.fns[i]? | failCase "missing caller"
    let changes := [{f with params := [⟨0,.Value⟩]}, {f with requires := [clause]},
      {f with ret := .Int wrong}]
    for changed in changes do
      let q := {p with fns := p.fns.set i changed}
      if IntegerEntry.nullary q i ret then failCase s!"changed signature at {i}"
    if IntegerEntry.nullary p i wrong then failCase "wrong requested integer"
  IO.println "Echo entries 8 and 9 checked with 47 rows, 6 signature edits and 2 result mismatches rejected"
