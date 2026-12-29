import HostEchoMain
import HostReadyInputs

open Makoto.S1 Schema Raw.Full Goal HostLive HostLive.Samples StaticFlow EchoMainRows
set_option autoImplicit false

private def rowEdits (g : Obligation) : List Obligation :=
  [{g with site := some 46}, {g with cls := .assertion}, {g with claim := .yes},
   {g with claim := (Term.bin .add accepted (.int 2)).range .U64},
   {g with binders := g.binders.set 34 ⟨34,.Int .U64,.version 22 0⟩},
   {g with binders := g.binders.set 44 ⟨44,.Bool,.version 28 0⟩}] ++
   increment.premises.map fun h => {g with hyps := g.hyps.map fun a => if a = h then .yes else a}

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := WindowRows.decode bytes | failCase "canonical Core"
  let some f := p.fns[10]? | failCase "entry"
  let some c := p.fns[14]? | failCase "closure"
  let some [g] := HostQuestions.goals p f | failCase "entry row"
  let some [] := HostQuestions.goals p c | failCase "closure rows"
  unless matchesRow g && verifyBytes bytes do failCase "Echo entry, closure or transfer"
  for (bad,j) in (rowEdits g).zipIdx do
    if matchesRow bad then failCase s!"accepted row edit {j}"
  let some code := f.body | failCase "entry body"
  let some loop := code[21]? | failCase "loop"
  let .While hd test invs dec body hints := loop.kind | failCase "accept loop"
  let some guardStmt := body[7]? | failCase "guard"
  let some head := body[8]? | failCase "increment"
  let .If _ [inc] other := head.kind | failCase "branch"
  let s := head.site
  let sp := head.span
  let some save := body[9]? | failCase "writeback"
  let edit := fun bs =>
    let loop : Stmt := ⟨.While hd test invs dec bs hints,loop.site,loop.span⟩
    {p with fns := p.fns.set 10 {f with body := some (code.set 21 loop)}}
  let altered := fun op k => edit (body.set 7 {guardStmt with kind := .Let 29 (.Binary op (.Copy 22) (.Const (.Int k .U64)))})
  let step := fun value => edit (body.set 8 ⟨.If (.Copy 29)
    [{inc with kind := .Let 30 (.Binary .Add (.Copy 22) (.Const (.Int value .U64)))}] other,s,sp⟩)
  let counter := [altered .Le "18446744073709551615", altered .Lt "18446744073709551614",
    step "2",edit (body.set 8 ⟨.If (.Copy 29) other [inc],s,sp⟩)]
  for (bad,j) in counter.zipIdx do
    if EchoMainRows.verify bad then failCase s!"accepted changed generated obligation {j}"
  let some [⟨.Call none (.Fn 7) args [],0,x⟩,last] := c.body | failCase "relay"
  let relay := fun ys => {p with fns := p.fns.set 14 {c with body := some (EchoClosure.callBody ys x last.span)}}
  let handoff := [relay (args.set 1 (.Value (.Copy 1))), relay (args.set 2 (.Value (.Copy 2))),
    relay ((args.set 1 (.Value (.Move 2))).set 2 (.Value (.Move 1)))]
  for (bad,j) in handoff.zipIdx do
    if EchoClosure.check bad || EchoMainRows.check bad then failCase s!"accepted relay edit {j}"
  let stale := edit (body.set 9 {save with kind := .Assign ⟨22,[]⟩ (.Copy 22)})
  unless EchoMainRows.verify stale && !EchoMainRows.check stale do failCase "stale writeback"
  if EchoMainRows.check {p with entry := some 14} then failCase "wrong entry"
  if verifyBytes (bytes ++ [32]) then failCase "noncanonical input"
  IO.println s!"Echo 10 overflow at 47 ({g.binders.length} binders, {g.hyps.length} hypotheses), 14 empty and transfer checked."
  IO.println s!"Rejected {(rowEdits g).length} row edits, {counter.length} counter edits, {handoff.length} relay edits, stale writeback, changed entry and trailing space."
