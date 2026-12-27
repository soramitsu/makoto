import HostTlsMainRows
import HostReadyInputs

/-! Exercise the actual entry table, each rule and each required
    hypothesis. Edits to the body retain the selection and row count. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def inspectRows (p : Schema.Program) (f : Func) : IO Nat := do
  let some gs := HostQuestions.walk p f none | failCase "missing TLS entry questions"
  unless gs.length == 37 && TlsMainRows.replay gs do failCase "TLS entry"
  if TlsMainRows.replay gs.reverse || TlsMainRows.replay gs.tail then failCase "entry inventory"
  let mut drops := 0
  for ((g,r),j) in (gs.zip TlsMainRows.rules).zipIdx do
    if TlsMainRows.replay (gs.set j {g with claim := .prop false}) ||
       TlsMainRows.replay (gs.set j {g with site := none}) ||
       TlsMainRows.replay (gs.set j {g with cls := .assertion}) then
      failCase s!"changed row {j}"
    for h in r.premises do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if WindowRows.applies {g with hyps := rest} r then failCase s!"missing premise {j}"
      drops := drops + 1
  return drops

private def alter (x : Stmt) : IO Stmt := do
  let k ← match x.kind with
    | .Let d (.Binary .Mul a _) => pure (StmtKind.Let d (.Binary .Mul a (.Const (.Int "9223372036854775807" .I64))))
    | .Let d (.Binary .Sub a _) => pure (.Let d (.Binary .Sub a (.Const (.Int "533327" .I64))))
    | .Let d (.Binary .Le a b) => pure (.Let d (.Binary .Ge a b))
    | .Let d (.Binary .Lt a b) => pure (.Let d (.Binary .Gt a b))
    | .BoundsCheck d _ q => pure (.BoundsCheck d (.Const (.Int "5" .Usize)) q)
    | .RangeCheck q lo _ d e => pure (.RangeCheck q lo (.Const (.Int "4097" .Usize)) d e)
    | _ => failCase "unsupported edit"
  return {x with kind := k}

private def reject (p : Schema.Program) (f : Func) (body : Block) (site : Nat) : IO Unit := do
  let some j := body.findIdx? (·.site == site) | failCase "entry site"
  let some x := body[j]? | failCase "statement"
  let edit ← alter x
  let g := {f with body := some (body.set j edit)}
  let q := {p with fns := p.fns.set 9 g}
  let some gs := HostQuestions.walk q g none | failCase s!"questions after edit {site}"
  unless gs.length == 37 && selection q [9,8,7,6,5] do failCase s!"lost selection or count {site}"
  if TlsMainRows.replay gs || TlsMainRows.verify q then failCase s!"accepted changed site {site}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected TLS"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless TlsMainRows.verifyBytes bs do failCase "entry certificate"
  let some p := WindowRows.decode bs | failCase "TLS decode"
  let some f := p.fns[9]? | failCase "entry"
  let some code := f.body | failCase "entry body"
  if Ceiling.scan p 96 2 code then failCase "three total frames"
  for i in [5,6,7,8] do
    if selection p ([9,8,7,6,5].erase i) then failCase s!"skipped callee {i}"
  let drops ← inspectRows p f
  let sites := [24,59,63,68,73,79,80,96,135,143,148,156]
  for site in sites do reject p f code site
  IO.println s!"TLS main 37 rows, 37 false claims, 74 tag edits, {drops} dropped premises, {sites.length} body edits, 4 missing callees and short depth"
