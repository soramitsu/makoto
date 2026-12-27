import EchoTyped

/-! Run the combined byte decision, then check a two-line read with
    an unfinished tail. Inspect only the prefix guaranteed by shift. -/
open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def consume (p : Program) (input : Value) (used take : Nat) : IO Value := do
  let .success frame := Calls.enter p 20 [input,number used .Usize] ⟨4096,2⟩ 8192 |
    issue "frame failed"
  unless frame.value == number take .Usize && frame.memory.live.store.locals[0]? == some input do
    issue "frame result or preserved argument"
  let .success result := Calls.enter p 6 [input,number take .Usize,number used .Usize]
    ⟨4096,2⟩ 8192 | issue "shift failed"
  let some output := result.memory.live.store.locals[0]? | issue "missing output"
  return output

def main (paths : List String) : IO Unit := do
  let [path] := paths | issue "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless EchoTyped.verify bs do issue "combined byte check"
  if EchoTyped.verify (bs ++ [10]) then issue "noncanonical bytes"
  let some p := Subset.readCore bs | issue "Core"
  for i in EchoSelection.slots do
    let some f := p.fns[i]? | issue "missing body"
    if EchoTyped.check {p with fns := p.fns.set i {f with body := none}} then
      issue "accepted missing implementation"
  let next ← consume p (EchoParse.input [97,10,98,99,10,100]) 6 2
  let last ← consume p next 4 3
  let .success frame := Calls.enter p 20 [last,number 1 .Usize] ⟨4096,2⟩ 8192 |
    issue "last frame failed"
  unless frame.value == number (2^64-1) .Usize do issue "incomplete tail"
  for xs in [[],[48],[49],[54,53,53,51,53],[54,53,53,51,54],[49,48,48,48,48,48],[255]] do
    let .success port := Calls.enter p 17 [EchoParse.input xs] ⟨4096,2⟩ 8192 | issue "parser"
    unless port.value == EchoParse.output (EchoPortLiteral.answer xs) do issue "wrong port"
  IO.println "Echo typed entries verified, 2 complete lines, 1 unfinished tail, 7 parser cases and 7 refusals."
