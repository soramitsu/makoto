import EchoLockReplay

/-! Replay four real callback traces from a nonzero parent tick with
    another suspended caller below it. Check acquisition and the final
    unlock event separately. -/
open Makoto.S1 Schema Raw.Full EchoLock
set_option autoImplicit false

private def failCheck {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def checkRun (p : Schema.Program) (caller : Cursor) (stmt : Stmt)
    (next : Raw.Window) (received sent got put : Int) : IO Unit := do
  let xs := ((List.replicate 38 empty).set 16 (number got .U64)).set 17 (number put .U64)
  let s : EchoLock.Frame := ⟨⟨xs,[],[]⟩,fun j => if j = 1 then some 4 else none⟩
  let some q := capture p stmt s | failCheck "bad capture"
  let b : Raw.Budget := ⟨64,2⟩
  let up := suspended caller next []
  let total := Context.budget up b
  let .success out := Calls.enter p 13 (arguments q (stats received sent)) b 100
    | failCheck "callback failed"
  let some after := (out.memory.live.store.locals[0]? : Option V) | failCheck "missing result"
  let .ok (cell,result) := EchoLock.run p b 100 q (stats received sent) | failCheck "lock failed"
  unless decide (cell = after) && decide (result = out.value) do failCheck "different publication"
  let enter := Raw.step Raw.machine p total {} caller
  unless enter.mark == .call && enter.status == .running && enter.state.live.unlock &&
      enter.state.live.fid == 13 && enter.state.saved.length == 2 do failCheck "wrong entry"
  let last :: back := out.choices.reverse | failCheck "no steps"
  let (.running,final) := Raw.run Raw.machine p total enter.state back.reverse
    | failCheck "callback control stopped early"
  let unlock := Raw.step Raw.machine p total last final
  let .block win :: [] := unlock.state.live.stack | failCheck "wrong resumed stack"
  unless unlock.mark == .ret && unlock.status == .switched && unlock.state.live.fid == 7 &&
      !unlock.state.live.waited && !unlock.state.live.unlock && unlock.state.saved.length == 1 &&
      unlock.state.ticks == caller.ticks + 1 + out.state.ticks && win.pc == 17 do
    failCheck "wrong lock exit"
  let low := Raw.step Raw.machine p {total with depth := 2} {} caller
  unless low.status == .abort .depth do failCheck "missing depth refusal"
  let late := Raw.step Raw.machine p {total with steps := caller.ticks} {} caller
  unless late.status == .abort .steps do failCheck "missing tick refusal"

def main (args : List String) : IO Unit := do
  let [file] := args | failCheck "expected echo.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bytes | failCheck "noncanonical or malformed Core"
  let some win := EchoLock.window p | failCheck "missing loop"
  let some (stmt,next) := EchoLock.locate p | failCheck "missing site"
  let caller : Cursor := ⟨⟨7,[.block win],true,false⟩,[⟨14,[],false,false⟩],37⟩
  let top : Int := 18446744073709551615
  for (received,sent,got,put) in [(0,0,1,2),(80,10,4,2),(top,7,1,0),(top,top,1,1)] do
    checkRun p caller stmt next received sent got put
  IO.println "echo: 4 unlock replays and 8 budget refusals OK"
