import HostFilesRun
import HostFilesRows
import HostReadyInputs

/-! Keep the row counts while moving the host write window or changing
    the value tested by the helper. Both edits must reopen a question. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def sites : List (Nat × Goal.Class) :=
  [(2,.assertion),(10,.assertion),(13,.assertion),(14,.specWf),(14,.specWf),
   (14,.assertion),(17,.assertion),(28,.bounds),(1,.postcondition)]

private def inspect (rows : List Obligation) : IO Unit := do
  let rules := FilesRows.rules FilesRows.files ++ [FilesRows.expected]
  unless rows.length == sites.length && rows.length == rules.length do failCase "row count"
  let mut drops := 0
  for ((g,(site,cls)),r) in (rows.zip sites).zip rules do
    unless g.site == some site && decide (g.cls = cls) && WindowRows.applies g r do
      failCase s!"unexpected row at site {site}"
    if rules.any (WindowRows.applies {g with claim := .prop false}) then failCase "false conclusion"
    for h in r.premises do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if rules.any (WindowRows.applies {g with hyps := rest}) then failCase "missing hypothesis"
      drops := drops + 1
  unless drops == 26 do failCase s!"wrong premise count {drops}"

private def changedRead (p : Schema.Program) (f : Func) (code : Block) : IO Unit := do
  let some call := code.find? (·.site == 11) | failCase "read site"
  let StmtKind.Call dst (.Fn 11) [fd,buf,.Value (.Const (.Int "1" .Usize)),narg,offsetArg] [] := call.kind |
    failCase "read shape"
  let args := [fd,buf,Arg.Value (.Const (.Int "0" .Usize)),narg,offsetArg]
  let move := {call with kind := .Call dst (.Fn 11) args []}
  let body := code.map fun x => if x.site == 11 then move else x
  let g := {f with body := some body}
  let q := {p with fns := p.fns.set 6 g}
  let some rows := HostQuestions.goals q g | failCase "moved read generation"
  unless rows.length == 8 && selection q [6,5] && !FilesRows.verify q do
    failCase "read window moved"

private def changedEquality (p : Schema.Program) (f : Func) : IO Unit := do
  let some [cmp,last] := f.body | failCase "comparison body"
  let StmtKind.Let dst (.Binary .Eq arg (.Const (.Int "37" .U8))) := cmp.kind |
    failCase "comparison shape"
  let wrong := {cmp with kind := .Let dst (.Binary .Eq arg (.Const (.Int "38" .U8)))}
  let g := {f with body := some [wrong,last]}
  let q := {p with fns := p.fns.set 5 g}
  let some rows := Goal.goals q g | failCase "changed equality generation"
  unless rows.length == 1 && selection q [6,5] && !FilesRows.verify q do
    failCase "equality changed"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Files"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless FilesRows.verifyBytes bs do failCase "Files certificate"
  let some p := WindowRows.decode bs | failCase "Files decode"
  let some f := p.fns[6]? | failCase "caller"
  let some code := f.body | failCase "body"
  unless Sequence.allowance 2 code == 96 do failCase "time bound"
  if selection p [6] || Sequence.chain p (Sequence.byValue 6) code || Ceiling.scan p 96 0 code then
    failCase "missing helper or insufficient depth"
  let some g := p.fns[5]? | failCase "leaf"
  let some rows := HostQuestions.goals p f | failCase "host questions"
  let some leaf := Goal.goals p g | failCase "ordinary question"
  inspect (rows ++ leaf)
  changedRead p f code
  changedEquality p g
  IO.println "Files 6 and 5, 8 + 1 checked rows, 9 false claims, 26 missing premises, shifted read and changed equality rejected"
