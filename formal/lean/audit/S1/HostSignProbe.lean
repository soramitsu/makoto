import HostSignRun
import HostReadyInputs

/-! Reject false claims and the loss of each required fact. Change both
    observed sentinels and a range endpoint inside the decoded program. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def controls (p : Schema.Program) (i : Nat) (rs : List WindowRows.Rule)
    (sites : List (Option Nat)) (needed : Nat) : IO Unit := do
  let some f := p.fns[i]? | failCase "missing function"
  let some gs := HostQuestions.walk p f none | failCase "missing host questions"
  unless gs.map (·.site) == sites && SignRows.replay rs gs do failCase "ordered claims"
  if SignRows.replay rs gs.reverse || SignRows.replay rs gs.tail then failCase "changed inventory"
  let mut drops := 0
  for ((g,r),j) in (gs.zip rs).zipIdx do
    if SignRows.replay rs (gs.set j {g with claim := .prop false}) then
      failCase s!"false claim at {i}/{j}"
    for h in r.premises do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if SignRows.replay rs (gs.set j {g with hyps := rest}) then
        failCase s!"missing premise at {i}/{j}"
      drops := drops + 1
  unless drops == needed do failCase s!"premise count at {i} was {drops}"

private def reject (p : Schema.Program) (j : Nat) (kind : StmtKind) : IO Unit := do
  let some f := p.fns[6]? | failCase "slot"
  let some body := f.body | failCase "body"
  let some x := body[j]? | failCase "statement"
  let changed := {f with body := some (body.set j {x with kind})}
  let q := {p with fns := p.fns.set 6 changed}
  let some gs := HostQuestions.walk q changed none | failCase "changed body lost its questions"
  unless gs.length == 13 && selection q [6,7] && SignRows.leaf q do
    failCase "changed body lost selection or callee"
  if SignRows.replay SignRows.rules gs || SignRows.verify q then
    failCase "changed body accepted"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Crypto"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless SignRows.program bs && !SignRows.program (bs ++ [0]) do failCase "combined caller and wrapper certificate"
  let some p := WindowRows.decode bs | failCase "Crypto decode"
  if selection p [6] then failCase "missing wrapper"
  controls p 6 SignRows.rules ([1,5,7,8,8,10,12,13,13,16,17,17,19].map some) 26
  controls p 7 (WindowRows.rules WindowRows.prefixLayout) [none,none,none,none,some 1,some 1,some 1,some 1] 21
  reject p 4 (.Let 3 (.Repeat (.Const (.Int "6" .U8)) 95))
  reject p 9 (.Let 6 (.Repeat (.Const (.Int "6" .U8)) 97))
  reject p 16 (.RangeCheck ⟨6,[]⟩ (.Const (.Int "0" .Usize)) (.Const (.Int "98" .Usize)) 10 11)
  let some g := p.fns[7]? | failCase "wrapper"
  let changed := {g with params := g.params.set 3 ⟨3,.Ref⟩}
  if SignRows.leaf {p with fns := p.fns.set 7 changed} then failCase "shared output"
  IO.println "Crypto sign 13 caller and 8 wrapper questions, 21 false claims, 47 dropped premises, 4 Core edits and trailing data rejected"
