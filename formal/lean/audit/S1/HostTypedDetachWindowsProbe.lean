import HostTypedDetachWindows

/-! Exercise the source-side premises independently of the witness
    files. The package fixes its own residual service and entry. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Shutdown.Joint.Passage.Frontier.ListenerSteps
open Balance.WindowsPair
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxRecDepth 65536

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let [rootDir] := args | bad "expected a Windows Core directory"
  let read := fun (name : String) => IO.FS.readBinFile (System.FilePath.mk rootDir / (name ++ ".json"))
  let bs := (← read "echo").data.toList
  let some (p,t,ids) := Balance.WindowsPair.inspect bs 2 108 19 | bad "service check"
  let some fid := Balance.WindowsPair.root p 64 | bad "task table"
  unless ids == [10] && fid == 10 && (Discharged.published t).length == 233 &&
      launches bs ids do bad "wrong entry or launch"
  let other := (← read "codec").data.toList
  unless launches other [] do bad "ordinary package"
  if launches bs [14] || launches bs [10,10] || launches bs [10,14] ||
      launches other ids || launches bs.dropLast ids then bad "wrong constructor or residual"
  IO.println "Echo entry 10, 233 questions and launch confirmed. Rejected five mismatches."
