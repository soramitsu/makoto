import HostGateCover
import HostGateExamples
import HostGateRows
import HostReadyInputs

/-! Check the two contract examples, all draw rows and all four body
    signatures. Include changes that preserve truth or question count. -/
open Makoto.S1 Schema Raw Full Goal ExampleGoals HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def examples (p : Schema.Program) : IO Nat := do
  let [a,b] := p.examples | failCase "examples"
  let [i] := a.args | failCase "first input"
  let some answer := a.outcome | failCase "proposed output"
  let extra := {i.before with kind := .Int "2"}
  let valid := {a with args := [{i with before := extra}]}
  unless Scalar.check p valid do failCase "alternate positive case"
  let edits := [[b,a],[b],[a,b,a],[valid,b],[{a with args := b.args},b],
    [a,{b with args := a.args}],[{a with positive := false},b],[a,{b with positive := true}],
    [{a with outcome := some {answer with kind := .Bool false}},b],
    [a,{b with outcome := some {answer with kind := .Bool false}}],
    [{a with name := {a.name with modName := "main"}},b],[a,{b with callee := 7}],
    [{a with args := [{i with before := {i.before with ty := .Int .I64}}]},b],
    [{a with args := [{i with after := some i.before}]},b]]
  for es in edits do
    if GateExamples.verify {p with examples := es} then failCase "accepted changed example"
  let more := {p with specFns := [⟨a.name,[],[],answer.ty,[],[],answer,false,false,false,a.span⟩]}
  let law := {p with lemmas := [⟨a.name,[],[],[],[],[],none,false,a.span⟩]}
  if GateExamples.verify more || GateExamples.verify law then failCase "extra declarations"
  return edits.length+2

private def table (p : Schema.Program) : IO Nat := do
  let some (g : Func) := p.fns[8]? | failCase "missing predicate"
  let [post] := g.ensures | failCase "predicate postcondition"
  let some d := g.locals[0]? | failCase "predicate input"
  let edits := [{p with entry := none},{p with entry := some 5},{p with fns := p.fns ++ [g]}]
  if edits.any GateCover.verify then failCase "changed entry or extra body"
  let mut n := edits.length
  for i in [5,6,7,8] do
    let some (f : Func) := p.fns[i]? | failCase "missing declaration"
    let changes := [
      {f with body := none},{f with intrinsic := some (.Host .Random)},
      {f with test := !f.test},{f with isPublic := !f.isPublic},
      {f with mayDiverge := !f.mayDiverge},{f with effects := .Net::f.effects},
      {f with name := {f.name with name := "altered"}},
      {f with name := {f.name with modName := "altered"}},
      {f with params := [⟨0,.Ref⟩]},{f with ret := .Int .I64},
      {f with requires := [post]},{f with ensures := post::f.ensures}]
    for changed in changes do
      if GateCover.verify {p with fns := p.fns.set i changed} then failCase s!"signature {i}"
    n := n + changes.length
  let wrong := {g with locals := g.locals.set 0 {d with ty := .Int .U16}}
  let indirect := {g with ensures := [{post with prop := {post.prop with kind := .Call 0 []}}]}
  for changed in [wrong,indirect] do
    if GateCover.verify {p with fns := p.fns.set 8 changed} then failCase "predicate signature"
  return n+2

private def draw (p : Schema.Program) : IO (Nat × Nat) := do
  let some f := p.fns[5]? | failCase "draw"
  let some gs := HostQuestions.goals p f | failCase "draw rows"
  if GateRows.replay gs.reverse || GateRows.replay gs.tail then failCase "inventory"
  let mut vars := 0
  let mut facts := 0
  for (g,i) in gs.zipIdx do
    for j in [:g.binders.length] do
      if GateRows.replay (gs.set i {g with binders := g.binders.eraseIdx j}) then
        failCase "missing binder"
      vars := vars+1
    for j in [:g.hyps.length] do
      if GateRows.replay (gs.set i {g with hyps := g.hyps.eraseIdx j}) then
        failCase "missing hypothesis"
      facts := facts+1
    for alt in [{g with site := none},{g with cls := .assertion},{g with claim := .prop false}] do
      if GateRows.replay (gs.set i alt) then failCase "changed claim or tag"
  let some rnd := p.fns[9]? | failCase "random"
  let [status,frame] := rnd.ensures | failCase "host clauses"
  for clauses in [[frame,status],[status],[status,status]] do
    if GateRows.verify {p with fns := p.fns.set 9 {rnd with ensures := clauses}} then
      failCase "changed random declaration"
  let some (entryFn : Func) := p.fns[6]? | failCase "entry"
  if GateRows.verify {p with fns := p.fns.set 6 {entryFn with body := f.body}} then
    failCase "nonempty entry rows"
  return (vars,facts)

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Gate"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless GateExamples.verifyBytes bs do failCase "declaration certificate"
  let some p := WindowRows.decode bs | failCase "Gate decode"
  unless GateCover.verify p && GateRows.verify p do failCase "Gate signatures or rows"
  let external ← examples p
  let edits ← table p
  let (vars,facts) ← draw p
  IO.println s!"Gate 4 signatures and 4 example questions, rejected {edits} table and {external} declaration edits"
  IO.println s!"Gate draw 2 rows and entry 0 rows, rejected {vars} binder drops, {facts} hypothesis drops and 12 other edits"
