import HostLedgerDecl
open Makoto.S1 Raw Full Goal HostReserve.VC.Package.Ledger
set_option autoImplicit false

private def failCheck {α : Type} (why : String) : IO α :=
  throw (IO.userError ("ledger " ++ why))

def main (args : List String) : IO Unit := do
  let [path] := args | failCheck "expected core.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := (jsonAt (bs.length + 1) bs).bind Schema.decode | failCheck "decode"
  let some spec := SpecQuestions.goals p 0 | failCheck "spec"
  let some lem := LemmaQuestions.goals p 0 | failCheck "lemma"
  unless spec.length == 3 && lem.length == 13 && p.examples.length == 3 do
    failCheck "question counts"
  for (q,i) in spec.zipIdx do
    unless DeclarationRows.accepts Decl.recipes q.obligation do failCheck s!"spec {i}"
  for (q,i) in lem.zipIdx do
    unless DeclarationRows.accepts Decl.recipes q do failCheck s!"lemma {i}"
  let mut count := 0
  for (e,i) in p.examples.zipIdx do
    let some qs := ExampleGoals.questions p e | failCheck "examples"
    for (q,j) in qs.zipIdx do
      unless Decl.accepts q do failCheck s!"example {i} question {j}"
      count := count + 1
  unless count == 9 && declarations p do failCheck "declarations"
  let some prev := lem[6]? | failCheck "precondition"
  let some sum := lem[12]? | failCheck "result"
  unless !DeclarationRows.accepts Decl.recipes {prev with binders := []} do
    failCheck "missing binder"
  unless !DeclarationRows.accepts Decl.recipes {sum with hyps := []} do
    failCheck "missing bounds"
  unless !DeclarationRows.accepts Decl.recipes {sum with claim := .prop false} do
    failCheck "changed result"
  unless !Decl.accepts (.not (.bin .eq (.int 0) (.app 3 .nil))) do
    failCheck "unsupported negation"
  unless !declarations {p with examples := p.examples.map fun e =>
      {e with positive := !e.positive}} do failCheck "flipped examples"
  IO.println "ledger specs=3 lemmas=13 example_questions=9 controls=5"
