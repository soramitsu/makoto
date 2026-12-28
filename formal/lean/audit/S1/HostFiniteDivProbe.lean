import HostFiniteDivDecl

/-! Pin the original signed division and remainder questions.
    Exercise changed assertions, signs and definitions. -/
open Makoto.S1 Schema Raw Full Raw.Full.Goal HostReserve.VC.Package
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected divrem Core"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := DivRem.verify bytes | failCase "divrem bodies"
  let mut bodies := 0
  for f in p.fns do
    if f.body.isSome then
      let some qs := goals p f | failCase "body questions"
      for g in qs do
        bodies := bodies+1
        if DivRem.accepts p {g with claim := .no} || DivRem.accepts p {g with hyps := []} then
          failCase "altered body"
  let mut specs := 0
  for i in List.range p.specFns.length do
    let some qs := SpecQuestions.goals p i | failCase "specification questions"
    for q in qs do
      let g := q.obligation
      unless DivRem.declaration g do failCase s!"missing spec question {specs}"
      if DivRem.declaration {g with claim := .no} then failCase "altered spec"
      specs := specs+1
    let some other := p.specFns[(i+1)%4]? | failCase "spec count"
    let alt := {p with specFns := p.specFns.set i other}
    if Derived.all DivRem.rule alt then failCase "changed spec function"
  let some qs := LemmaQuestions.goals p 0 | failCase "lemma questions"
  let mut lemmas := 0
  for g in qs do
    unless DivRem.declaration g do failCase s!"missing lemma question {lemmas}"
    if DivRem.declaration {g with claim := .no} then failCase "altered lemma"
    lemmas := lemmas+1
  for e in p.examples do
    if DivRem.examples {p with examples := [{e with positive := !e.positive}]} then
      failCase "reversed sign"
  unless (DivRem.complete bytes).isSome do failCase "divrem package"
  if (DivRem.complete (bytes ++ [10])).isSome then failCase "trailing bytes"
  unless bodies == 11 && p.specFns.length == 4 && specs == 3 && p.lemmas.length == 1 &&
      lemmas == 14 && p.examples.length == 7 &&
      p.examples.all (fun e => (ExampleGoals.questions p e).any fun q => q.length == 2) do
    failCase "counts"
  IO.println "DivRem, 11 body, 3 spec, 14 lemma and 14 example questions, 51 controls"
