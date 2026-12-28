import HostCodecDecl

open Makoto.S1 Raw Full Goal HostReserve.VC.Package
set_option autoImplicit false

private def refuse {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (paths : List String) : IO Unit := do
  let [path] := paths | refuse "expected Codec Core"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := Codec.complete bytes | refuse "codec package"
  let mut bodies := 0
  let mut laws := 0
  let mut specs := 0
  let mut lemmas := 0
  let mut examples := 0
  for f in p.fns do
    if f.body.isSome then
      let some qs := goals p f | refuse "missing body"
      for g in qs do
        if Codec.accepts p {g with claim := .no} then refuse "changed body"
        if g.cls == .lemmaLaw then laws := laws+1 else bodies := bodies+1
  for i in [:p.specFns.length] do
    let some qs := SpecQuestions.goals p i | refuse "missing spec"
    for q in qs do
      if Codec.declaration {q.obligation with claim := .no} then refuse "changed spec"
      specs := specs+1
  for i in [:p.lemmas.length] do
    let some qs := LemmaQuestions.goals p i | refuse "missing lemma"
    for q in qs do
      if Codec.declaration {q with claim := .no} then refuse "changed lemma"
      lemmas := lemmas+1
  for e in p.examples do
    let some qs := ExampleGoals.questions p e | refuse "missing examples"
    examples := examples+qs.length
    if Codec.examples {p with examples := [{e with positive := !e.positive}]} then
      refuse "reversed example"
  let [enc,dec] := p.specFns | refuse "spec count"
  if Codec.declarations {p with specFns := [dec,enc]} then refuse "swapped definitions"
  if (Codec.complete (bytes ++ [10])).isSome then refuse "trailing byte"
  IO.println s!"Codec, {bodies} body, {laws} law, {specs} spec, {lemmas} lemma, {examples} example questions, {bodies+laws+specs+lemmas+p.examples.length+2} controls"
