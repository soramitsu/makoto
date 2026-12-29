import HostMixedBudget

/-! Read and perturb the two functions at Echo's first call. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo startup " ++ msg))

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoModel.decode bs | bad "decode"
  unless p.package == "echo" && Coverage.Transcript.entryShape p &&
      Coverage.Transcript.Startup.check p do bad "start"
  let some f := p.fns[10]? | bad "main"
  let some g := p.fns[8]? | bad "callee"
  let some helper := p.fns[5]? | bad "send"
  let some (st :: tail) := f.body | bad "main body"
  let body : List Schema.StmtKind := [.Call none (.Fn 8) [] [],
    .Call (some 1) (.Fn 8) [] [],.Call (some 0) (.Fn 9) [] [],.Unreachable]
  for k in body do
    let changed := {f with body := some ({st with kind := k} :: tail)}
    if Coverage.Transcript.Startup.check {p with fns := p.fns.set 10 changed} then bad "changed call"
  let edits := [{g with body := none},{g with body := some []},{g with params := helper.params}]
  for edit in edits do
    if Coverage.Transcript.Startup.check {p with fns := p.fns.set 8 edit} then bad "changed callee"
  IO.println "Echo verified first call from 10 to 8, initial and post-call stores. Refused 7 changes."
