import EchoDeclarations
import HostReadyInputs

/-! Run the original specification traversals and the fourteen example
    transcripts. Change one premise or conclusion at a time, then
    regenerate the declarations with the opposite proposed outcomes. -/
open Makoto.S1 Schema Raw Full Goal HostLive.Samples
open EchoDeclarations
set_option autoImplicit false
set_option maxRecDepth 8192

private def specs (p : Schema.Program) : IO Unit := do
  for slot in [0,1] do
    let some qs := SpecQuestions.goals p slot | failCase "specification generation"
    let check := if slot == 0 then EchoSpecs.decimal else EchoSpecs.port
    let facts := if slot == 0 then EchoSpecs.tests else [EchoSpecs.bounded EchoSpecs.index]
    unless check qs do failCase "specification rows"
    for (q,j) in qs.zipIdx do
      let g := q.obligation
      if check (qs.set j {q with obligation := {g with claim := .prop false}}) then
        failCase "false specification claim"
      for h in facts do
        let left := g.hyps.filter fun t => decide (t ≠ h)
        if check (qs.set j {q with obligation := {g with hyps := left}}) then
          failCase "missing specification guard"

private def examples (p : Schema.Program) : IO Unit := do
  let some gs := p.examples.mapM (ExampleGoals.transcript p) | failCase "example generation"
  unless replay p gs do failCase "example questions"
  if replay p gs.tail || replay p gs.reverse then failCase "changed group order"
  let mut direct := 0
  for (group,i) in gs.zipIdx do
    for ((k,t),j) in group.zipIdx do
      if ExampleGoals.Closed.decideTerm p t == some true then direct := direct + 1
      if replay p (gs.set i (group.set j (k,.prop false))) then failCase s!"false example claim {i}/{j}"
      if replay p (gs.set i (group.set j (.specWf,t))) then failCase s!"changed example kind {i}/{j}"
  unless direct == 38 do failCase "unexpected number of model-dependent terms"
  for (e,i) in p.examples.zipIdx do
    let swapped := {e with positive := !e.positive}
    let some qs := ExampleGoals.transcript p swapped | failCase s!"sign switch not generated {i}"
    if qs.all (fun r => EchoExamples.accepts p r.2) then failCase s!"wrong sign {i}"
    if item swapped == item e then failCase "sign metadata"
  for (a,b) in [(0,1),(2,3),(4,5),(6,7),(11,13)] do
    let some x := p.examples[a]? | failCase "missing allowed case"
    let some y := p.examples[b]? | failCase "missing forbidden case"
    let edited := {x with args := y.args, outcome := y.outcome}
    let some qs := ExampleGoals.transcript p edited | failCase "changed result failed to generate"
    if item edited == item x || qs.all (fun r => EchoExamples.accepts p r.2) then
      failCase s!"changed example result {a}"
  if verify {p with examples := p.examples.reverse} then failCase "reordered declarations"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Echo"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoModel.decode bs | failCase "Echo decode"
  unless verify p do failCase "declaration certificate"
  specs p
  examples p
  IO.println "Echo 4 specification and 40 example questions in 14 cases, 44 false claims, 6 dropped guards, 40 changed tags, 14 sign flips, 5 changed outcomes"
