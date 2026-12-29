import EchoParseBytes

/-! Compare the projected and original parser on ordinary and boundary
    inputs. Structural comparison must also detect an unchanged count
    of obligations with a different length bound. -/
open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def contract (p : Program) (f : Func) : IO Unit := do
  let [post] := f.ensures | issue "expected one clause"
  let .Match res [someArm,noneArm] := post.prop.kind | issue "expected Option"
  let .Some (some b) := someArm.pattern | issue "expected binder"
  let change := fun arms =>
    {f with ensures := [{post with prop := {post.prop with kind := .Match res arms}}]}
  let edits := [
    {f with params := [⟨0,.RefMut⟩]}, {f with ret := .Option (.Int .U32)},
    {f with body := none}, {f with requires := [post]}, {f with ensures := []},
    {f with ensures := [post,post]}, change [noneArm,someArm],
    change [{someArm with pattern := .Some (some {b with id := 1})},noneArm],
    change [someArm,{noneArm with body := {noneArm.body with kind := .Bool true}}]]
  for bad in edits do
    if EchoParse.check {p with fns := p.fns.set 17 bad} 17 then issue "changed parser accepted"
  let narrow := {p with fns := [f], types := [], examples := [], lemmas := [], consts := []}
  let some gs := goals narrow f | issue "narrow goals"
  unless gs.length == 40 && !wide narrow && !EchoParse.sameGoals p narrow f do
    issue "missed changed slice bound"

private def run (p : Program) (xs : List Int) (o : Option Int) : IO Unit := do
  let .success out := Calls.enter p 17 [EchoParse.input xs] ⟨2048,2⟩ 4096 |
    issue s!"failed execution on {xs}"
  unless out.value == EchoParse.output o do issue s!"wrong result on {xs}"

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := EchoModel.decode bytes | issue "noncanonical Core"
  let some f := p.fns[17]? | issue "function slot"
  unless EchoParse.check p 17 do issue "parser check"
  let some gs := goals p f | issue "unhandled body"
  unless gs.length == 40 do issue "parser questions"
  contract p f
  let q := EchoParse.project p 17 f
  for program in [p,q] do
    for n in List.range 256 do
      run program [n] (if 49 ≤ n && n ≤ 57 then some (n - 48 : Nat) else none)
    for (text,want) in [("",none),("00",none),("00001",some 1),("7007",some 7007),
      ("65534",some 65534),("65535",some 65535),("65536",none),("99999",none),
      ("000001",none),("+80",none),("1 ",none),("8.0",none)] do
      run program (text.toUTF8.data.toList.map fun x => Int.ofNat x.toNat) want
  IO.println "Echo parser matched 40 goals, 10 controls and 268 inputs on both programs."
