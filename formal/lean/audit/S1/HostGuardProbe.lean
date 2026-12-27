import HostGuardRows
import HostReadyInputs

/-! Regenerate both sets of rows. Check their site and class, their
    specific rule, the conclusion and every necessary hypothesis. -/
open Makoto.S1 Schema Raw Full Goal HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def inspect (p : Schema.Program) (i : Nat) : IO Nat := do
  let some f := p.fns[i]? | failCase "missing Echo caller"
  let some rows := HostQuestions.goals p f | failCase "missing generated goals"
  let x := GuardRows.echo
  let expected : List (Nat × Goal.Class) :=
    [(10,.overflow),(11,.bounds),(11,.bounds)] ++ if i == 9 then [(14,.overflow)] else []
  unless rows.length == expected.length do failCase "number of Echo questions"
  let mut count := 0
  for ((g,(site,cls)),r) in (rows.zip expected).zip (GuardRows.rules x) do
    unless g.site == some site && decide (g.cls = cls) && WindowRows.applies g r do
      failCase s!"question mismatch in slot {i} at site {site}"
    if GuardRows.accepts x {g with claim := .prop false} then failCase "false claim"
    for h in r.premises do
      let rest := g.hyps.filter fun t => decide (t ≠ h)
      if GuardRows.accepts x {g with hyps := rest} then failCase "missing hypothesis"
      count := count + 1
  unless GuardRows.verify p i x do failCase "Echo questions"
  for changed in [{x with width := 4},{x with test := {x.test with high := 6}},
      {x with index := x.test.value},{x with updated := x.initial}] do
    if GuardRows.verify p i changed then failCase "wrong layout"
  return count

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Echo"
  let p ← program path
  let first ← inspect p 8
  let second ← inspect p 9
  unless first == 19 && second == 20 do failCase "premise counts"
  IO.println "Echo 8 and 9, 3 + 4 checked rows, 7 false claims, 39 missing hypotheses and 8 layout changes rejected"
