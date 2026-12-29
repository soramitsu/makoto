import HostEchoServeRows
import HostReadyInputs

/-! Exercise the full generator fallback on the decoded Echo function.
    A zero update at the outer loop counter removes strict descent. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def inspect (rows : List Obligation) : IO Nat := do
  unless EchoServeRows.layout rows && rows.length == 20 do failCase "changed site or class order"
  let mut drops := 0
  for (g,site,cls,r) in rows.zip EchoServeRows.sequence do
    unless EchoServeRows.accepts g && WindowRows.applies g r do failCase s!"unmatched row {site}"
    if EchoServeRows.accepts {g with claim := .prop false} then failCase "false claim"
    for h in r.premises do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if EchoServeRows.accepts {g with hyps := rest} then failCase s!"missing premise at {site}"
      drops := drops + 1
    if site == 22 && decide (cls = .termination) then
      let rest := g.binders.filter fun v => v.id != 38
      if EchoServeRows.accepts {g with binders := rest} then failCase "missing frame carrier"
  if EchoServeRows.layout rows.reverse then failCase "reordered rows"
  let some lock := rows.getLast? | failCase "missing lock question"
  if EchoServeRows.layout (rows.set 19 {lock with binders := []}) then failCase "missing lock marker"
  return drops

private def change (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failCase "handler"
  let some loop := code[3]? | failCase "outer loop"
  let StmtKind.While header guardExpr invs decr body flag := loop.kind | failCase "guard"
  let some add := body[0]? | failCase "increment"
  let StmtKind.Let dst (.Binary .Add arg (.Const (.Int "1" .U64))) := add.kind | failCase "attempt count"
  let fixed := {add with kind := .Let dst (.Binary .Add arg (.Const (.Int "0" .U64)))}
  let stmt := {loop with kind := .While header guardExpr invs decr (body.set 0 fixed) flag}
  let altered := {f with body := some (code.set 3 stmt)}
  let q := {p with fns := p.fns.set 7 altered}
  let some rows := HostQuestions.goals q altered | failCase "lost changed questions"
  unless rows.length == 20 && !EchoServeRows.verify q do failCase "stuck outer rank"
  let some rank := rows[2]? | failCase "missing descent"
  if EchoServeRows.accepts rank then failCase "accepted zero increment"
  if EchoServeRows.verify {p with fns := p.fns.set 7 {f with effects := [.Net]}} then
    failCase "missing thread effect"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := WindowRows.decode bs | failCase "Core"
  let some f := p.fns[7]? | failCase "serve_connection"
  let some rows := HostQuestions.goals p f | failCase "generator"
  let drops ← inspect rows
  unless p.package == "echo" && EchoServeRows.verifyBytes bs &&
      !EchoServeRows.verifyBytes (bs ++ [32]) do failCase "bytes"
  change p f
  IO.println s!"Echo serve_connection, 20 projected questions, {drops} premise deletions, 20 false claims and 6 structural changes rejected"
