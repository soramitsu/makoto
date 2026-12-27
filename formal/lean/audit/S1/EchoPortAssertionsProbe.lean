import EchoPortAssertions

/-! Recheck the closed parser selection and exercise its original calls.
    Every comparison must depend on both generated aliases and the
    complete returned clause for the particular supplied constant. -/
open Makoto.S1 Schema Raw Full Goal EchoPortLiteral
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (s : String) : IO α := throw (IO.userError s)

private def leaves : Term → List Term
  | .bin .and a b => leaves a ++ leaves b
  | t => [t]

private def inputs (p : Program) (i : Nat) (n : Nat) : IO Nat := do
  let some f := p.fns[i]? | issue "missing caller"
  let some gs := goals p f | issue "unsupported caller"
  unless gs.length == n do issue "wrong assertion count"
  let mut comparisons := 0
  for g in gs do
    unless inferred g do issue "unproved assertion"
    let changes := [{g with binders := []},{g with hyps := []},{g with cls := .termination},
      {g with claim := .prop false},{g with claim := .bin .and g.claim (.prop false)}]
    if changes.any inferred then issue "accepted changed assertion"
    for t in leaves g.claim do
      let some (k,xs) := (g.hyps.filterMap candidate).find? (fun (k,xs) => supports g t k xs) |
        issue "missing result equality"
      let remove := fun h => {g with hyps := g.hyps.filter (fun u => decide (u ≠ h))}
      let bad := [
        remove (clause k xs), remove (alias (k+1) k), remove (alias (k+2) (k+1)),
        {g with binders := g.binders.filter (·.id != k)},
        {g with claim := .bin .eq (variableAt (k+2)) (output (some 65536))}]
      if bad.any inferred then issue "accepted incomplete call or wrong result"
      let .success out := Calls.enter p 17 [EchoParse.input xs] ⟨2048,2⟩ 4096 |
        issue "parser failed"
      unless out.value == EchoParse.output (answer xs) do issue "parser disagrees"
      comparisons := comparisons+1
  let .success out := Calls.enter p i [] ⟨65536,2⟩ 131072 | issue "caller failed"
  unless out.value == unit do issue "wrong caller result"
  return comparisons

private def redirect (p : Program) (i j c : Nat) : IO Unit := do
  let some f := p.fns[i]? | issue "no caller"
  let some body := f.body | issue "no code"
  let some stmt := body[j]? | issue "no call"
  let .Call dst (.Fn 17) [.Const _] [] := stmt.kind | issue "wrong call"
  let edit := {stmt with kind := .Call dst (.Fn 17) [.Const c] []}
  let changed := {f with body := some (body.set j edit)}
  let q := {p with fns := p.fns.set i changed}
  let some before := goals p f | issue "no original goals"
  let some after := goals q changed | issue "ill-formed control"
  unless Subset.check q selection.contains && before.length == after.length &&
      !(after.all inferred) && !EchoPortLiteral.check q do
    issue "failed to distinguish changed call"

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless EchoPortLiteral.verify bs do issue "parser selection rejected"
  let some p := Subset.readCore bs | issue "wrong Core"
  unless EchoRows.allRows.length == 40 && !Subset.check p [11,19].contains do
    issue "parser or call closure changed"
  let first ← inputs p 11 1
  let other ← inputs p 19 5
  unless first == 2 && other == 19 do issue "changed comparison count"
  redirect p 11 0 10
  redirect p 19 13 10
  IO.println "Echo port checks proved 46 rows across 3 functions and ran 2 callers and 21 parser inputs."
  IO.println "Rejected 30 assertion and 105 comparison edits, 2 changed calls and 1 missing callee."
