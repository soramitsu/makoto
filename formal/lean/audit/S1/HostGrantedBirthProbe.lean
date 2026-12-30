import HostGrantedBirthRelease

/-! Recheck both archives and the listener check on the same Core.
    A nonzero initial cursor or a late handoff invalidates the prefix. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Shutdown.Joint.Passage.Frontier.ListenerSteps.Balance
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
set_option autoImplicit false
set_option maxRecDepth 16384

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

private def readEcho (root : System.FilePath) (arch : String) : IO (List UInt8 × List (List UInt8)) := do
  let path := root / arch / "echo"
  let file := (← IO.FS.readBinFile (path / "ofuda")).data.toList
  let size := ((← path.readDir).filter fun d => d.fileName.endsWith ".cert").size
  let mut rows := []
  for i in [:size] do
    rows := (← IO.FS.readBinFile (path / s!"{i}.cert")).data.toList :: rows
  return (file,rows.reverse)

def main (args : List String) : IO Unit := do
  let [dir] := args | bad "expected paired Windows directory"
  let root := System.FilePath.mk dir
  let bs := (← IO.FS.readBinFile (root / "inputs" / "echo.json")).data.toList
  let prelude := (← IO.FS.readBinFile (root / "Prelude.lean")).data.toList
  let (xf,xs) ← readEcho root "x86_64"
  let (yf,ys) ← readEcho root "aarch64"
  let some (_,_,[10],_,_,10) := WindowsPair.release bs xf xs yf ys prelude 2 108 19 64
    | bad "paired release"
  for oracle in [grant,fun i => decide (i < 2),fun _ => false] do
    let pick := fun (_ : HostReserve.VC.Input) => oracle
    for minimum in [0,57] do
      let some (p,s,t) := Projected.Grant.Family.uncappedSetup bs pick minimum 19 | bad "setup"
      let v := Transcript.Startup.Observation.node emptyObs s.first.before
      unless Handles.uncapped p v && t.tasks.next == 2 do bad "handoff"
      if Handles.uncapped p {v with data := {v.data with next := 1}} then bad "cursor"
      if Handles.uncapped p {v with ctrl := {v.ctrl with ticks := 58}} then bad "expired budget"
      if Handles.uncapped p {v with ctrl := {v.ctrl with ticks := 64}} then bad "late listener"
  if (WindowsPair.release bs xf xs yf ys.dropLast prelude 2 108 19 64).isSome then
    bad "missing ARM64 evidence"
  IO.println s!"Checked {xs.length} x64 and {ys.length} ARM64 claims, six listener setups, changed cursors, expired budgets and missing evidence."
