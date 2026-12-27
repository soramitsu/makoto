import EchoRowsChecked

/-! Exercise the exact decision used in the conclusion of certified.
    A satisfying proof for a different table is insufficient. -/
open Makoto.S1 Schema Raw Full Goal EchoRows
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless EchoRows.verify allRows bytes 17 do issue "parser rows differ"
  let some p := EchoModel.decode bytes | issue "noncanonical Core"
  let a::b::tail := allRows | issue "too few rows"
  let (j,t)::vars := a.vars | issue "missing input"
  let _::hs := a.hyps | issue "missing byte domain"
  let edit := fun r => r::b::tail
  let changes := [
    b::tail, b::a::tail, edit b,
    edit {a with vars := (j+1,t)::vars},
    edit {a with vars := (j,.Bool)::vars},
    edit {a with hyps := hs},
    edit {a with claim := .prop false}]
  for (rows,i) in changes.zipIdx do
    if EchoRows.accepts rows p 17 then issue s!"accepted table edit {i}"
  let some f := p.fns[17]? | issue "function"
  let some body := f.body | issue "parser body"
  let some (Schema.Stmt.mk (.Let dst (.Binary .Eq left (.Const (.Int "0" .Usize)))) site sp) := body[1]? |
    issue "initial length test"
  let changed := StmtKind.Let dst (.Binary .Eq left (.Const (.Int "1" .Usize)))
  let g := {f with body := some (body.set 1 ⟨changed,site,sp⟩)}
  let q := {p with fns := p.fns.set 17 g}
  let some altered := goals q g | issue "changed parser failed generation"
  unless EchoParse.check q 17 && altered.length == 40 && !EchoRows.accepts allRows q 17 do
    issue "different length test with the same count"
  for (program,want) in [(p,some (1:Int)),(q,none)] do
    let .success result := Calls.enter program 17 [EchoParse.input [49]] ⟨2048,2⟩ 4096 |
      issue "changed example did not execute"
    unless result.value == EchoParse.output want do issue "expected a changed result on 1"
  IO.println s!"Echo parser verified {allRows.length} semantic rows and refused {changes.length} table edits."
