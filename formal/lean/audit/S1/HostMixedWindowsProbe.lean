import HostMixedWindows

/-! Preserve all signed example duties and refuse edits which would
    change the single remaining entry judgment. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo declarations " ++ msg))

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Coverage.Transcript.release bs .parent | bad "declaration route"
  unless p.package == "echo" && Echo.Entrants.check p && Echo.ordinary.length == 13 &&
      (Echo.bodies p).length == 16 do bad "entry inventory"
  let some rows := p.examples.mapM (ExampleGoals.transcript p) | bad "examples"
  let some specs := (List.range p.specFns.length).mapM (SpecQuestions.goals p) | bad "definitions"
  let refined := rows.flatten.countP fun r => decide (r.1 = .refinement)
  unless specs.length == 2 && specs.flatten.length == 4 && p.lemmas.isEmpty &&
      rows.length == 14 && rows.flatten.length == 40 && refined == 6 do bad "question inventory"
  let some f := p.fns[10]? | bad "main"
  let some g := p.fns[5]? | bad "send"
  let changed := [{f with mayDiverge := false},{f with body := none},
    {f with params := g.params},{f with requires := g.requires},{f with ensures := g.ensures}]
  for edit in changed do
    if Coverage.Transcript.entryShape {p with fns := p.fns.set 10 edit} then bad "changed main"
  if Coverage.Transcript.entryShape {p with entry := some 14} then bad "changed entry"
  let some first := p.examples.head? | bad "example"
  if EchoDeclarations.verify {p with examples := p.examples.set 0 {first with positive := !first.positive}} ||
      EchoDeclarations.verify {p with examples := p.examples.reverse} then bad "changed examples"
  let clean := rows.map fun xs => xs.filter fun r => decide (r.1 ≠ .refinement)
  if EchoDeclarations.replay p clean then bad "dropped refinements"
  if (Coverage.Transcript.release (bs ++ [0]) .parent).isSome then bad "changed bytes"
  IO.println "Echo checked 4 specification and 40 example questions including 6 refinements. Verified 13 ordinary entries, distinguished 2 shared entries and retained parent safety at 10. Refused 10 changes."
