import HostUpgradeRows
import HostReadyInputs

/-! Reject altered negative-length checks in all three positions,
    a changed early status and oversized range endpoints. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def questions (p : Schema.Program) (f : Func) : IO Unit := do
  let some gs := HostQuestions.walk p f none | failCase "upgrade questions"
  let sites := [4,9,31,35,36,36,38,45,46,46,47,48,48,49,50,50,52]
  unless gs.map (·.site) == sites.map some && UpgradeRows.replay gs do failCase "question order"
  if UpgradeRows.replay gs.reverse || UpgradeRows.replay gs.tail then failCase "changed inventory"
  let mut drops := 0
  for ((g,r),j) in (gs.zip UpgradeRows.rules).zipIdx do
    if UpgradeRows.replay (gs.set j {g with claim := .prop false}) then
      failCase s!"false claim {j}"
    for h in r.premises do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if UpgradeRows.replay (gs.set j {g with hyps := rest}) then
        failCase s!"missing premise {j}"
      drops := drops + 1
  unless drops == 69 do failCase s!"premise count {drops}"

private def invert (x : Stmt) : IO Stmt := do
  let .Let dst (.Binary .Lt a b) := x.kind | failCase "negative length comparison"
  return {x with kind := .Let dst (.Binary .Gt a b)}

private def changed (x : Stmt) : IO Stmt := do
  match x.kind with
  | .Let .. => invert x
  | .If c yes (head::tail) => do
    let bad ← invert head
    return {x with kind := .If c yes (bad::tail)}
  | .If c [a,b,v] [] =>
    let bad := {v with kind := .Return (some (.Const (.Int "-4096" .I64)))}
    return {x with kind := .If c [a,b,bad] []}
  | .RangeCheck q lo _ d e =>
    return {x with kind := .RangeCheck q lo (.Const (.Int "4097" .Usize)) d e}
  | _ => failCase "changed statement"

private def reject (p : Schema.Program) (f : Func) (body : Block) (site : Nat) : IO Unit := do
  let some j := body.findIdx? (·.site == site) | failCase "site"
  let some x := body[j]? | failCase "statement"
  let edit ← changed x
  let g := {f with body := some (body.set j edit)}
  let q := {p with fns := p.fns.set 7 g}
  let some gs := HostQuestions.walk q g none | failCase s!"questions after edit {site}"
  unless gs.length == 17 && selection q [7,6,5] && TlsRows.verify q do
    failCase s!"lost selection or credential proof {site}"
  if UpgradeRows.replay gs || UpgradeRows.verify q then failCase s!"accepted changed upgrade {site}"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected TLS"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless UpgradeRows.verifyBytes bs do failCase "upgrade certificate"
  let some p := WindowRows.decode bs | failCase "TLS decode"
  let some f := p.fns[7]? | failCase "upgrade function"
  let some code := f.body | failCase "upgrade body"
  if selection p [7,6] || selection p [7,5] || Ceiling.scan p 96 1 code then
    failCase "missing callee or short depth"
  questions p f
  for site in [19,20,24,28,46,48,50] do reject p f code site
  if UpgradeRows.signature {f with params := f.params.set 2 ⟨2,.RefMut⟩} then
    failCase "changed slice permission"
  for (j,t) in [(0,Ty.Int .U64),(1,Ty.Int .I8),(2,Ty.Slice (.Int .I8))] do
    let some d := f.locals[j]? | failCase "parameter declaration"
    if UpgradeRows.signature {f with locals := f.locals.set j {d with ty := t}} then
      failCase s!"changed parameter type {j}"
  IO.println "TLS upgrade 17 questions, 17 false claims, 69 dropped premises, 7 body edits, 4 signature edits"
