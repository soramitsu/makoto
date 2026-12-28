import HostFiniteMaskDecl

/-! Count the original body and declaration questions and keep
    independently generated call laws separate. -/
open Makoto.S1 Schema Raw Full Raw.Full.Goal HostReserve.VC.Package
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected mask Core"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := Mask.complete bytes | failCase "mask package"
  let mut count := 0
  let mut laws := 0
  for f in p.fns do
    if f.body.isSome then
      let some qs := goals p f | failCase "body questions"
      for g in qs do
        if g.cls == .lemmaLaw then laws := laws+1 else count := count+1
        if Mask.accepts p {g with claim := .no} || Mask.accepts p {g with hyps := []} then
          failCase "altered body"
  let some [spec] := SpecQuestions.goals p 0 | failCase "specification question"
  let some [one,two] := LemmaQuestions.goals p 0 | failCase "lemma questions"
  for g in [spec.obligation,one,two] do
    if Mask.declaration p {g with claim := .no} then failCase "altered declaration"
  for e in p.examples do
    if Mask.examples {p with examples := [{e with positive := !e.positive}]} then
      failCase "reversed sign"
  let [s] := p.specFns | failCase "spec list"
  let .Machine .BitXor .U32 args := s.body.kind | failCase "toggle body"
  let alt := {p with specFns := [{s with body := {s.body with kind := .Machine .BitAnd .U32 args}}]}
  if Derived.all Mask.rule alt || (Mask.complete (bytes ++ [10])).isSome then
    failCase "changed operation or trailing bytes"
  unless count == 4 && laws == 2 && p.lemmas.length == 1 && p.examples.length == 2 &&
      p.examples.all (fun e => (ExampleGoals.questions p e).any fun qs => qs.length == 2) do
    failCase "counts"
  IO.println "Mask, 4 body questions, 2 call laws, 1 spec, 2 lemma and 4 example questions, 19 controls"
