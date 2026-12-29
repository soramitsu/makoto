import HostTlsRows
import HostReadyInputs

/-! Keep both row counts and the static call edge while changing the
    source of the capacity or the result of the rejecting branch. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def question (g : Obligation) : IO Unit := do
  let x := TlsRows.tls
  let r := TlsRows.rule x
  unless g.site == some 4 && decide (g.cls = .postcondition) &&
      r.premises.length == 5 && WindowRows.applies g r do failCase "credential row"
  for h in r.premises do
    let rest := g.hyps.filter fun t => decide (t ≠ h)
    if WindowRows.applies {g with hyps := rest} r then failCase "missing result clause"
  if WindowRows.applies {g with claim := .prop false} r then failCase "false claim"
  let wrong := {x with buffer := WindowRows.bytes 0}
  if WindowRows.applies g (TlsRows.rule wrong) then failCase "wrong buffer"

private def capacity (p : Schema.Program) (f : Func) (code : Block) : IO Unit := do
  let some size := code[2]? | failCase "capacity read"
  let StmtKind.Let dst (.Len ⟨1,[]⟩) := size.kind | failCase "output length"
  let other := {size with kind := .Let dst (.Len ⟨0,[]⟩)}
  let g := {f with body := some (code.set 2 other)}
  let q := {p with fns := p.fns.set 6 g}
  let some [changed] := HostQuestions.goals q g | failCase "changed capacity row"
  unless selection q [6,5] && TlsRows.leaf q && !TlsRows.verify q &&
      !WindowRows.applies changed (TlsRows.rule TlsRows.tls) do failCase "wrong capacity"

private def result (p : Schema.Program) (f : Func) : IO Unit := do
  let some code := f.body | failCase "missing helper"
  let some clause := code[4]? | failCase "return branch"
  let StmtKind.If check [ret] [] := clause.kind | failCase "conditional return"
  let StmtKind.Return (some (.Const (.Int "-22" .I64))) := ret.kind | failCase "reject status"
  let wrong := {ret with kind := .Return (some (.Const (.Int "-23" .I64)))}
  let body := code.set 4 {clause with kind := .If check [wrong] []}
  let g := {f with body := some body}
  let q := {p with fns := p.fns.set 5 g}
  let some altered := Goal.goals q g | failCase "changed helper generation"
  unless altered.length == 13 && selection q [6,5] && TlsRows.caller q &&
      !TlsRows.verify q && !altered.all Subset.Scalar.accepts do failCase "changed result"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected TLS"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless TlsRows.verifyBytes bs do failCase "credential certificate"
  let some p := WindowRows.decode bs | failCase "TLS decode"
  let some f := p.fns[6]? | failCase "credential"
  let some code := f.body | failCase "missing body"
  if selection p [6] || Sequence.chain p (Sequence.pairValues 6) code || Ceiling.scan p 96 0 code then
    failCase "missing helper or insufficient depth"
  let some [row] := HostQuestions.goals p f | failCase "caller questions"
  let some g := p.fns[5]? | failCase "credential size"
  question row
  capacity p f code
  result p g
  IO.println "TLS 6 and 5, 1 + 13 checked rows, 5 missing premises, false claim, wrong buffer, capacity and status edits rejected"
