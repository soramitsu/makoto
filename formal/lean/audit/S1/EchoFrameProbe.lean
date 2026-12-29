import EchoFrameChecked

/-! Test the ordered semantic rows and a changed delimiter. Observe all
    possible single bytes and short inputs containing LF, CR and NUL. -/
open Makoto.S1 Schema Raw Full Goal EchoRows
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def sentinel : Nat := 18446744073709551615

private def expected (xs : List Int) (limit : Nat) : Nat :=
  let n := min limit xs.length
  let j := xs.idxOf 10
  if j < n then j + 1 else if n == limit then sentinel else 0

private def trial (p : Program) (xs : List Int) (limit want : Nat) : IO Unit := do
  let args := [EchoParse.input xs,number limit .Usize]
  let .success out := Calls.enter p 20 args ⟨1024,2⟩ 2048 | issue "frame did not return"
  unless out.value == number want .Usize &&
      out.memory.live.store.locals[0]? == some (EchoParse.input xs) do
    issue s!"wrong frame for {xs}, {limit}"

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := EchoModel.decode bytes | issue "noncanonical Core"
  let rows := EchoRows.Frame.allRows
  unless rows.length == 33 && selected rows p 20 do issue "frame rows differ"
  let a::b::tail := rows | issue "too few rows"
  let (j,t)::vars := a.vars | issue "missing input"
  let _::hs := a.hyps | issue "missing byte domain"
  let edit := fun r => r::b::tail
  let changes := [
    b::tail,b::a::tail,edit b,edit {a with vars := (j+1,t)::vars},
    edit {a with vars := (j,.Bool)::vars},edit {a with hyps := hs},
    edit {a with claim := .prop false}]
  for (changed,i) in changes.zipIdx do
    if selected changed p 20 then issue s!"accepted table edit {i}"
  let some f := p.fns[20]? | issue "missing frame"
  let some code := f.body | issue "frame body"
  let some (Schema.Stmt.mk (.While tests condition invariants decreases body flag) 1 span) := code[1]? |
    issue "frame loop"
  let some (Schema.Stmt.mk (.Let 9 (.Binary .Eq (.Copy 8) (.Const (.Int "10" .U8)))) 10 sp) :=
    body[2]? | issue "delimiter comparison"
  let changed := StmtKind.Let 9 (.Binary .Eq (.Copy 8) (.Const (.Int "13" .U8)))
  let loop := StmtKind.While tests condition invariants decreases (body.set 2 ⟨changed,10,sp⟩) flag
  let g := {f with body := some (code.set 1 ⟨loop,1,span⟩)}
  let q := {p with fns := p.fns.set 20 g}
  let some altered := goals q g | issue "changed frame failed generation"
  unless altered.length == rows.length && Subset.check q [20].contains &&
      selected (altered.map row) q 20 && !selected rows q 20 do
    issue "changed delimiter with the same goal count"
  trial q [10,13] 2 2
  let mut count := 0
  let mut samples : List (List Int) := [[]]
  for _ in [:4] do
    for xs in samples do
      for limit in [:5] do
        trial p xs limit (expected xs limit)
        count := count + 1
    samples := samples.flatMap fun xs => [0,10,13,255].map fun x => x::xs
  for j in [:256] do
    let xs : List Int := [j]
    trial p xs sentinel (expected xs sentinel)
    count := count + 1
  IO.println s!"Echo frame verified {rows.length} semantic rows, {changes.length} table edits, 1 code edit and {count} executions."
