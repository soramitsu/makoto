import EchoStatsRows
import HostReadyInputs
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
open EchoStats
set_option autoImplicit false
set_option maxRecDepth 8192

private def questions (p : Schema.Program) (i : Nat) (rules : List WindowRows.Rule) : IO Nat := do
  let some f := p.fns[i]? | failCase "slot"
  let some gs := PairQuestions.goals p f | failCase "counter questions"
  if replay gs.reverse rules || replay gs.tail rules then failCase s!"changed inventory at {i}"
  let mut drops := 0
  for ((q,r),j) in (gs.zip rules).zipIdx do
    let g := q.goal
    if matchesRule {g with claim := .prop false} r then failCase s!"false claim {i}/{j}"
    if matchesRule {g with binders := g.binders.filter (·.id != 0)} r then
      failCase s!"missing binder {i}/{j}"
    for h in r.premises do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if matchesRule {g with hyps := rest} r then failCase s!"missing premise {i}/{j}"
      drops := drops + 1
  return drops

private def changed : StmtKind → StmtKind
  | .Let d (.Binary .Le a b) => .Let d (.Binary .Gt a b)
  | .Let d (.Binary .Add a _) => .Let d (.Binary .Add a (.Const (.Int "3" .U64)))
  | .Let d (.Use _) => .Let d (.Use (.Const (.Int "0" .U64)))
  | .Assign q _ => .Assign q (.Copy 1)
  | .Call none c [a,_,b] [] => .Call none c [a,.Value (.Const (.Int "3" .U64)),b] []
  | k => k

private def edit (atSite : Nat) : Block → Block
  | [] => []
  | ⟨.If c yes no,site,sp⟩::rest =>
    ⟨.If c (edit atSite yes) (edit atSite no),site,sp⟩::edit atSite rest
  | ⟨k,site,sp⟩::rest =>
    ⟨if site == atSite then changed k else k,site,sp⟩::edit atSite rest

private def reject (p : Schema.Program) (i : Nat) (rules : List WindowRows.Rule)
    (tags : Labels) (sites : List Nat) : IO Unit := do
  let some f := p.fns[i]? | failCase "missing declaration"
  let some code := f.body | failCase "missing body"
  for site in sites do
    let g := {f with body := some (edit site code)}
    let u := {p with fns := p.fns.set i g}
    let some gs := PairQuestions.goals u g | failCase s!"generation lost at {i}/{site}"
    unless labels gs == tags do failCase s!"labels changed at {i}/{site}"
    if replay gs rules then failCase s!"accepted edit {i}/{site}"

private def constructorEdits (p : Schema.Program) : IO Unit := do
  let some f := p.fns[15]? | failCase "missing constructor"
  let some (⟨.Let d (.Struct t [a,b]),site,sp⟩::tail) := f.body | failCase "constructor syntax"
  let one := Schema.Operand.Const (.Int "1" .U64)
  for args in [[one,b],[a,one]] do
    let g := {f with body := some (⟨.Let d (.Struct t args),site,sp⟩::tail)}
    let u := {p with fns := p.fns.set 15 g}
    let some gs := PairQuestions.goals u g | failCase "lost constructor questions"
    unless labels gs == emptyLabels && StatsConstructor.verdict u g == some false do
      failCase "changed initial pair"

private def closureEdits (p : Schema.Program) : IO Unit := do
  let some f := p.fns[13]? | failCase "missing forwarding closure"
  let some code := f.body | failCase "missing forwarding body"
  let g := {f with body := some (edit 0 code)}
  if (PairQuestions.goals {p with fns := p.fns.set 13 g} g).isSome then
    failCase "changed forwarded operand"
  let some child := p.fns[14]? | failCase "missing worker"
  let plain := {child with effects := child.effects.erase .Thread}
  if (HostQuestions.projected {p with fns := p.fns.set 14 plain} plain).isSome then
    failCase "missing thread effect"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Echo"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless verifyBytes bs do failCase "counter certificate"
  let some p := WindowRows.decode bs | failCase "Echo decode"
  let forward ← questions p 13 EchoStats.closure
  let writes ← questions p 16 EchoStats.record
  let tests ← questions p 18 consumer
  let drops := forward + writes + tests
  unless drops == 196 do failCase s!"premise count {drops}"
  reject p 16 EchoStats.record recordLabels [2,5,6,10,13,14,16,18,19,21,22]
  reject p 18 consumer testLabels [2,4,6,8]
  constructorEdits p
  closureEdits p
  IO.println "Echo Stats 23 questions, 20 false claims, 20 missing binders, 196 dropped premises, 19 edits"
