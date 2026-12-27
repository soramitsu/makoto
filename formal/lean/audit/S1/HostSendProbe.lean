import HostSendRows
import HostReadyInputs

/-! Pin all generated send obligations. Remove every matched hypothesis
    and both required binders. Also change the actual counted update. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def sites : List (Nat × Goal.Class) :=
  List.replicate 4 (1,.invariantEntry) ++ List.replicate 4 (1,.invariantPreserved) ++
  [(1,.termination),(3,.overflow),(7,.overflow)] ++ List.replicate 5 (12,.postcondition) ++
  [(13,.overflow),(14,.overflow)] ++ List.replicate 5 (17,.postcondition)

private def inspect (p : Schema.Program) (rows : List Obligation) : IO Unit := do
  let x := SendRows.echo
  unless rows.length == sites.length do failCase "send question count"
  let rules := SendRows.initRows x :: SendRows.groups x
  let mut drops := 0
  let mut binders := 0
  for ((g,(site,cls)),i) in (rows.zip sites).zipIdx do
    unless g.site == some site && decide (g.cls = cls) && SendRows.accepts p x g do
      failCase s!"send question {i} mismatch"
    let [group] := rules.filter (SendRows.applies g) | failCase "template overlap"
    if SendRows.accepts p x {g with claim := .prop false} then failCase "false claim"
    for h in group.1 do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if SendRows.accepts p x {g with hyps := rest} then failCase "missing premise"
      drops := drops + 1
    if i ≥ 4 then
      for id in [5,6] do
        let rest := g.binders.filter fun v => v.id != id
        if SendRows.accepts p x {g with binders := rest} then failCase "missing binder"
        binders := binders + 1
  unless drops == 281 && binders == 38 do failCase s!"send edits {drops} {binders}"

private def change (p : Schema.Program) (f : Func) : IO Unit := do
  let some [first,loop,last] := f.body | failCase "send body"
  let StmtKind.While header guardExpr invs decr body unfoldFlag := loop.kind | failCase "send loop"
  let some inc := body[4]? | failCase "attempt count"
  let StmtKind.Let d (.Binary .Add arg (.Const (.Int "1" .Usize))) := inc.kind |
    failCase "send increment"
  let changed := {inc with kind := .Let d (.Binary .Add arg (.Const (.Int "2" .Usize)))}
  let action := StmtKind.While header guardExpr invs decr (body.set 4 changed) unfoldFlag
  let g := {f with body := some [first,{loop with kind := action},last]}
  let q := {p with fns := p.fns.set 5 g}
  let some altered := HostQuestions.goals q g | failCase "changed generation"
  unless selection q [5] && altered.length == 23 && !SendRows.verify q 5 SendRows.echo do
    failCase "changed attempt count"
  let some (TypeDef.Struct progress) := p.types[0]? | failCase "report type"
  let bad := {progress with fields := progress.fields.take 2}
  if SendRows.verify {p with types := p.types.set 0 (.Struct bad)} 5 SendRows.echo then
    failCase "truncated progress record"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Echo"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless SendRows.verifyBytes bs 5 SendRows.echo do failCase "send certificate"
  let some p := WindowRows.decode bs | failCase "decode"
  let some f := p.fns[5]? | failCase "send slot"
  let some rows := HostQuestions.goals p f | failCase "send questions"
  inspect p rows
  change p f
  IO.println "Echo send_all, 23 checked rows, 23 false claims, 281 missing premises, 38 missing binders, changed increment and short report rejected"
