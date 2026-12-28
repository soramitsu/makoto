import GateBundle

/-! A false test, wrong predicate result, additional unchecked body,
    or changed contract-example sign must fail the combined proof. -/
open Makoto.S1 Schema Raw.Full GateRaw
set_option autoImplicit false

private def failCheck {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCheck "expected gate.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  unless Bundle.verify bytes do failCheck "unverified bundle"
  let some p := Release.decode bytes | failCheck "bad Core"
  let some f := p.fns[5]? | failCheck "no draw"
  let some h := p.fns[6]? | failCheck "no main"
  let some test := p.fns[7]? | failCheck "no test"
  let some g := p.fns[8]? | failCheck "no predicate"
  let some (stmt :: tail) := test.body | failCheck "no assertion"
  let .Ghost (.Assert prop hint) := stmt.kind | failCheck "wrong test"
  let .Binary .Eq a b := prop.kind | failCheck "wrong equality"
  let falseEq : Spec := {prop with kind := .Binary .Eq a {b with kind := .Int "3"}}
  let bad := {test with body := some ({stmt with kind := .Ghost (.Assert falseEq hint)} :: tail)}
  let some (cmp :: ret) := g.body | failCheck "no comparison"
  let eq := StmtKind.Let 1 (.Binary .Eq (.Copy 0) (.Const (.Int "0" .U8)))
  let swapped := {g with body := some ({cmp with kind := eq} :: ret)}
  let [yes,no] := p.examples | failCheck "wrong example count"
  unless yes.positive && !no.positive do failCheck "wrong signs"
  for wrong in [bad,swapped] do
    let some [goal] := Goal.goals p wrong | failCheck "missing negative goal"
    unless Raw.Full.Static.function p wrong && !Goal.ScalarReplay.check goal do
      failCheck "accepted a false claim"
  for q in [{p with fns := p.fns.set 7 bad},{p with fns := p.fns.set 8 swapped},
      {p with fns := p.fns ++ [bad]},{p with fns := p.fns ++ [h]},
      {p with fns := p.fns.set 5 {f with ensures := g.ensures}},
      {p with fns := p.fns.set 5 {f with mayDiverge := false}},
      {p with examples := [{yes with positive := false},no]},
      {p with examples := [yes,{no with positive := true}]},
      {p with examples := [yes,no,{yes with callee := p.fns.length}]}] do
    if Bundle.check q then failCheck "changed program accepted"
  if Bundle.verify (bytes ++ [10]) then failCheck "noncanonical bytes accepted"
  IO.println "gate: 4 bodies, 2 examples, 2 false goals and 10 bundle refusals OK"
