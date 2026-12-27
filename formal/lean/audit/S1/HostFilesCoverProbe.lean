import HostFilesCover
import HostReadyInputs

/-! Exercise the package table on canonical Core. Each change below
    targets a checked condition of the body inventory or signature. -/
open Makoto.S1 Schema HostLive HostLive.Samples StaticFlow.FilesCover
set_option autoImplicit false
set_option maxRecDepth 8192

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Files"
  let p ← Samples.program path
  unless verify p do failCase "Files body table"
  let some (expected : Func) := p.fns[5]? | failCase "missing expected"
  let some (files : Func) := p.fns[6]? | failCase "missing files"
  let some (entry : Func) := p.fns[7]? | failCase "missing main"
  let replaceAt (i : Nat) (f : Func) := {p with fns := p.fns.set i f}
  let edits : List Schema.Program := [
    {p with entry := some 6},
    {p with entry := none},
    {p with fns := p.fns ++ [entry]},
    replaceAt 5 {expected with body := none},
    replaceAt 6 {files with body := none},
    replaceAt 7 {entry with body := none},
    replaceAt 5 {expected with mayDiverge := true},
    replaceAt 6 {files with mayDiverge := true},
    replaceAt 7 {entry with mayDiverge := true},
    replaceAt 5 {expected with ensures := []},
    replaceAt 6 {files with ensures := expected.ensures},
    replaceAt 7 {entry with ensures := expected.ensures},
    replaceAt 5 {expected with requires := expected.ensures},
    replaceAt 6 {files with requires := expected.ensures},
    replaceAt 7 {entry with requires := expected.ensures},
    replaceAt 5 {expected with name := files.name},
    replaceAt 6 {files with name := expected.name},
    replaceAt 7 {entry with name := expected.name},
    replaceAt 5 {expected with params := []},
    replaceAt 6 {files with params := expected.params},
    replaceAt 7 {entry with params := expected.params},
    replaceAt 5 {expected with ret := .Int .U8},
    replaceAt 6 {files with ret := .Bool},
    replaceAt 7 {entry with ret := .Bool}]
  for changed in edits, i in [:edits.length] do
    if verify changed then failCase s!"accepted Files table edit {i + 1}"
  IO.println s!"Accepted Files and rejected {edits.length} table edits."
