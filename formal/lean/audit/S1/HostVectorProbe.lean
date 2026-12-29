import HostCryptoRun
import HostReadyInputs

/-! Preserve the original five rows and the two successful empty walks.
    Reject a different callee even if its goal count is also zero. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def questions (p : Schema.Program) (f : Func) : IO Unit := do
  let some gs := HostQuestions.walk p f none | failCase "vectors walk"
  let rs := VectorRows.rules
  unless gs.map (·.site) == [3,6,12,15,18].map some && SignRows.replay rs gs do
    failCase "question order"
  if SignRows.replay rs gs.reverse || SignRows.replay rs gs.tail then failCase "changed inventory"
  let mut drops := 0
  for ((g,r),j) in (gs.zip rs).zipIdx do
    if SignRows.replay rs (gs.set j {g with claim := .prop false}) then
      failCase s!"false claim {j}"
    for h in r.premises do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if SignRows.replay rs (gs.set j {g with hyps := rest}) then
        failCase s!"missing premise {j}"
      drops := drops + 1
  unless drops == 8 do failCase "premise count"

private def altered (p : Schema.Program) (f : Func) (body : Block) (site : Nat) : IO Unit := do
  let some j := body.findIdx? (·.site == site) | failCase "site"
  let some x := body[j]? | failCase "statement"
  let bad := StmtKind.Return (some (.Const (.Int "4" .U8)))
  let kind : StmtKind ← match x.kind with
    | .Ghost (.Assert claim hint) =>
      pure (.Ghost (.Assert {claim with kind := .Bool false} hint))
    | .If c yes no => pure (.If c (yes.map fun s => {s with kind := bad}) no)
    | .Return _ => pure bad
    | _ => failCase "expected assertion or return"
  let g := {f with body := some (body.set j {x with kind})}
  let q := {p with fns := p.fns.set 5 g}
  let some gs := HostQuestions.walk q g none | failCase "changed vector walk"
  unless gs.length == 5 && selection q [8,5,6,7] do failCase "changed vector selection"
  if SignRows.replay VectorRows.rules gs || VectorRows.verify q then
    failCase s!"changed vector statement {site}"

private def emptyQuestions (p : Schema.Program) (g : Func) : IO Unit := do
  let some [] := Goal.goals p g | failCase "ordinary main goals"
  let some [] := HostQuestions.walk p g none | failCase "host main goals"
  let some [] := HostQuestions.goals p g | failCase "ordered main goals"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Crypto"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless CryptoRun.verifyBytes bs && !CryptoRun.verifyBytes (bs ++ [0]) do failCase "vector certificate"
  let some p := WindowRows.decode bs | failCase "Crypto decode"
  let some f := p.fns[5]? | failCase "vectors"
  let some g := p.fns[8]? | failCase "main"
  let some body := f.body | failCase "vectors body"
  let some [x,y] := g.body | failCase "main body"
  if selection p [8,5,6] || Ceiling.scan p 96 1 body || Ceiling.scan p 96 2 [x,y] ||
      VectorRows.verify {p with entry := some 5} then failCase "selection, depth or entry"
  questions p f
  for site in [3,5,12,14,18] do altered p f body site
  emptyQuestions p g
  let call := {x with kind := .Call (some 0) (.Fn 6) [] []}
  let ret := {y with kind := .Return (some (.Const (.Int "0" .U8)))}
  for code in [[call,y],[x,ret]] do
    let changed := {g with body := some code}
    let q := {p with fns := p.fns.set 8 changed}
    emptyQuestions q changed
    unless selection q [8,5,6,7] && !VectorRows.verify q do failCase "changed zero-question main"
  IO.println "Crypto vectors 5 questions, main 0 in both walks, 5 false claims, 8 dropped premises, 8 Core edits"
