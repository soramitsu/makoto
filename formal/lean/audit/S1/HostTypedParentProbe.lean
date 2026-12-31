import HostTypedParentWrite

/-! Check both possible parent counter destinations on decoded Echo,
    including coverage of additional frames. -/
open Makoto.S1 Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.ListenerFrames (check)
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let file := System.FilePath.mk root / "echo.json"
  let some p := Raw.decodeAll (← IO.FS.readBinFile file).data.toList | fail "Echo decode"
  let some f := p.fns[10]? | fail "Echo function"
  unless p.package == "echo" && p.entry == some 10 && check p do fail "parent word slots"
  for i in [42,46] do
    let some d := f.locals[i]? | fail s!"missing slot {i}"
    let bad := {f with locals := f.locals.set i {d with ty := .Bool}}
    if check {p with fns := p.fns.set 10 bad} then fail s!"changed slot {i}"
    if check {p with fns := p.fns ++ [bad]} then fail s!"additional frame slot {i}"
  IO.println "Checked Echo parent counter destinations and rejected four declaration edits."
