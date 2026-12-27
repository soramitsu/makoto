import EchoShiftChecked

/-! Compare the actual row certificate with a changed but still checked
    loop. Observe each admissible offset for short sample buffers. -/
open Makoto.S1 Schema Raw Full Goal EchoRows
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def trial (p : Program) (xs : List Int) (k used : Nat) (want : List Int) : IO Unit := do
  let args := [EchoParse.input xs,number k .Usize,number used .Usize]
  let .success out := Calls.enter p 6 args ⟨1024,2⟩ 2048 | issue "shift did not return"
  unless out.value == Full.unit && out.memory.live.store.locals[0]? == some (EchoParse.input want) do
    issue s!"wrong shift for {xs}, {k}, {used}"

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := EchoModel.decode bytes | issue "noncanonical Core"
  let rows := EchoRows.Shift.allRows
  unless EchoRows.selected rows p 6 do issue "shift rows differ"
  let a::b::tail := rows | issue "too few rows"
  let (j,t)::vars := a.vars | issue "missing input"
  let _::hs := a.hyps | issue "missing byte domain"
  let edit := fun r => r::b::tail
  let changes := [
    b::tail, b::a::tail, edit b, edit {a with vars := (j+1,t)::vars},
    edit {a with vars := (j,.Bool)::vars}, edit {a with hyps := hs},
    edit {a with claim := .prop false}]
  for (changed,i) in changes.zipIdx do
    if EchoRows.selected changed p 6 then issue s!"accepted table edit {i}"
  let some f := p.fns[6]? | issue "missing shift"
  let some body := f.body | issue "shift body"
  let some (Schema.Stmt.mk (.Let dst (.Use (.Const (.Int "0" .Usize)))) 0 sp) := body[0]? |
    issue "initial offset"
  let changed := StmtKind.Let dst (.Use (.Const (.Int "1" .Usize)))
  let g := {f with body := some (body.set 0 ⟨changed,0,sp⟩)}
  let q := {p with fns := p.fns.set 6 g}
  let some altered := goals q g | issue "changed shift failed generation"
  unless altered.length == rows.length && Subset.check q [6].contains &&
      selected (altered.map row) q 6 && !selected rows q 6 do
    issue "changed offset with the same goal count"
  trial q [10,255] 1 2 [10,255]
  let mut count := 0
  for n in [:6] do
    let xs : List Int := [10,255,0,97,13].take n
    for used in [:n+1] do
      for k in [:used+1] do
        let take := used - k
        trial p xs k used (((xs.drop k).take take) ++ xs.drop take)
        count := count + 1
  IO.println s!"Echo shift verified {rows.length} semantic rows, {changes.length} table edits, 1 code edit and {count} executions."
