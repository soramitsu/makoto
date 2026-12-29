import EchoSelection

/-! Check the entire selection in one program. Keep the second call
    well typed in the controls, with its original number of rows. -/
open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192
private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def edit (p : Program) (site : Nat) (k : String) : IO Unit := do
  let some f := p.fns[12]? | issue "missing caller"
  let some body := f.body | issue "no code"
  let some stmt := body[site]? | issue "no call"
  let .Call none (.Fn 6) [a,.Value (.Const (.Int _ .Usize)),b] [] := stmt.kind | issue "call"
  let changed := StmtKind.Call none (.Fn 6) [a,.Value (.Const (.Int k .Usize)),b] []
  let g := {f with body := some (body.set site {stmt with kind := changed})}
  let q := {p with fns := p.fns.set 12 g}
  let some gs := goals q g | issue "generation failed"
  unless gs.length == 9 && Subset.check q EchoSelection.slots.contains &&
      !(gs.all (EchoSelection.supports q)) && !EchoSelection.check q do
    issue "edited shift accepted"

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless EchoSelection.verify bs do issue "joint check failed"
  let some p := Subset.readCore bs | issue "Core"
  let mut rowCount := 0
  let mut premises := 0
  for entry in EchoSelection.slots.zip [27,1,9,40,5,33] do
    let (i,len) := entry
    let some f := p.fns[i]? | issue "missing function"
    let some gs := goals p f | issue "generation failed"
    unless gs.length == len do issue "changed inventory"
    rowCount := rowCount + len
    if i == 12 then
      for (g,r) in gs.zip EchoPair.candidates do
        if EchoSelection.supports p {g with claim := .prop false} then issue "false conclusion"
        for h in r.1 do
          let edited := {g with hyps := g.hyps.filter (· != h)}
          if EchoSelection.supports p edited then issue "missing premise"
          premises := premises + 1
  unless rowCount == 115 && premises == 27 do issue s!"{rowCount} rows, {premises} premises"
  if Subset.check p (EchoSelection.slots.erase 6).contains then issue "unclosed call"
  edit p 1 "1"
  edit p 3 "2"
  let .success out := Calls.enter p 12 [] ⟨2048,2⟩ 4096 | issue "caller failed"
  unless out.value == Full.unit do issue "wrong caller result"
  IO.println s!"Echo checked {rowCount} questions in 6 bodies, including 9 in the two-shift caller."
  IO.println s!"Rejected {premises} missing premises, 9 false claims, 2 altered shifts and 1 missing callee."
