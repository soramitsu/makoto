import ValidatorBridgeVisitorCases
import DataSubsetCert

/-! Compare the two extractions on canonical Windows programs and
    run both cycle implementations on the function and lemma graphs. -/
open Makoto.S1 Raw.Full.Goal ValidatorBridge
set_option autoImplicit false

private def accepted (g : Graph) : Bool :=
  let transitions := 2 * g.length + g.flatten.length + 1
  (traverse g).isSome && match Stack.steps g transitions (Stack.start g) with
    | .success => true
    | _ => false

def main (args : List String) : IO Unit := do
  let mut functions := 0
  let mut lemmas := 0
  let mut functionEdges := 0
  let mut lemmaEdges := 0
  let mut statementSteps := 0
  let mut ghostSteps := 0
  for path in args do
    let bs := (← IO.FS.readBinFile path).data.toList
    let some p := Subset.readCore bs | throw (IO.userError s!"noncanonical input {path}")
    let executable := Visitor.table p
    let ghost := Visitor.Ghost.table p
    unless executable == graph p do throw (IO.userError s!"function graph mismatch in {p.package}")
    unless accepted executable do throw (IO.userError s!"function cycle check failed in {p.package}")
    unless accepted ghost do throw (IO.userError s!"lemma cycle check failed in {p.package}")
    for f in p.fns do
      if let some body := f.body then statementSteps := statementSteps + Visitor.count body
    for l in p.lemmas do
      if let some body := l.body then ghostSteps := ghostSteps + Visitor.Ghost.cost body
    functions := functions + executable.length
    lemmas := lemmas + ghost.length
    functionEdges := functionEdges + executable.flatten.length
    lemmaEdges := lemmaEdges + ghost.flatten.length
  IO.println s!"Windows visitors: {args.length} packages, {functions} functions, {functionEdges} distinct targets, {statementSteps} iterator steps"
  IO.println s!"Lemma visitors: {lemmas} lemmas, {lemmaEdges} distinct target, {ghostSteps} iterator steps"
