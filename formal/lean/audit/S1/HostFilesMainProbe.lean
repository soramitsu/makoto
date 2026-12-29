import HostFilesRelease
import HostReadyInputs

/-! Alter the entry, a real assertion, a U32 call argument and a single
    literal byte. The latter edits preserve the number of obligations. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def questions (p : Schema.Program) (f : Func) : IO Unit := do
  let some rows := HostQuestions.goals p f | failCase "missing entry questions"
  let mut drops := 0
  let rules := FilesMainRows.rules
  unless rows.length == 3 && rules.length == 3 do failCase "main row count"
  for (g,r) in rows.zip rules, site in [3,10,25] do
    unless g.site == some site && decide (g.cls = .assertion) && WindowRows.applies g r do
      failCase s!"entry question {site}"
    if FilesMainRows.accepts {g with claim := .prop false} then failCase "false claim"
    for h in r.premises do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if FilesMainRows.accepts {g with hyps := rest} then failCase "missing premise"
      drops := drops + 1
  unless drops == 11 do failCase "entry premise count"

private def reject (p : Schema.Program) (mustProve : Bool) : IO Unit := do
  let some f := p.fns[7]? | failCase "missing changed entry"
  let some rows := HostQuestions.goals p f | failCase "changed generation"
  unless rows.length == 3 && selection p [7,6,5] && FilesRows.verify p &&
      rows.all FilesMainRows.accepts == mustProve && !FilesMainRows.verify p do
    failCase "accepted wrong entry or lost selection"

private def edits (p : Schema.Program) (f : Func) (body : Block) : IO Unit := do
  let some assertion := body[3]? | failCase "argument claim"
  let StmtKind.Ghost (.Assert prop hint) := assertion.kind | failCase "expected assertion"
  let SpecKind.Binary .Le lhs rhs := prop.kind | failCase "expected upper bound"
  let bad := {prop with kind := .Binary .Le lhs {rhs with kind := .Int "3"}}
  let tighter := {assertion with kind := .Ghost (.Assert bad hint)}
  let edited := fun (n : Nat) s => {p with fns := p.fns.set 7 {f with body := some (body.set n s)}}
  reject (edited 3 tighter) false
  let some sleep := body[19]? | failCase "sleep statement"
  let other := {sleep with kind := .Call (some 10) (.Fn 12) [.Value (.Const (.Int "6" .U32))] []}
  reject (edited 19 other) true
  let some c := p.consts[0]? | failCase "environment key"
  let SpecKind.Array (a::rest) := c.value.kind | failCase "key bytes"
  let key := {c with value := {c.value with kind := .Array ({a with kind := .Int "88"}::rest)}}
  let changed := {p with consts := p.consts.set 0 key}
  unless (Constant.bytes changed 0).isSome do failCase "invalid replacement key"
  reject changed true
  reject {p with entry := some 6} true

private def calls (p : Schema.Program) (f : Func) (body : Block) : IO Unit := do
  for i in [6,12,13,15,16,28] do
    let some instr := body[i]? | failCase "call index"
    let StmtKind.Call dst (.Fn j) xs [] := instr.kind | failCase "call shape"
    let changed := fun (k : Nat) ys =>
      let s := {instr with kind := .Call dst (.Fn k) ys []}
      {p with fns := p.fns.set 7 {f with body := some (body.set i s)}}
    if FilesMainRows.schedule (changed 5 xs) ||
        FilesMainRows.schedule (changed j (.Value (.Copy 0) :: xs)) then
      failCase "wrong target or extra argument"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Files"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless FilesRelease.verify bs && !FilesRelease.verify (bs ++ [0]) do failCase "Files entry certificate"
  let some p := WindowRows.decode bs | failCase "Files decode"
  let some f := p.fns[7]? | failCase "missing entry"
  let some body := f.body | failCase "entry body"
  if selection p [7,6] || selection p [7,5] || Ceiling.scan p 96 1 body then
    failCase "missing child or insufficient depth"
  calls p f body
  questions p f
  edits p f body
  IO.println "Files entry 7 and callees 6, 5, 12 checked rows, 3 false claims, 11 missing premises, 4 program edits, 12 call changes and an extra byte rejected"
