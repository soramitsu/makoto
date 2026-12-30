import HostMixedShutdownJointRejected
import HostTaskRoundWorkerCut

/-! A raw worker fault can precede any listener park. Keep the
    input, policy, parent grant and worker schedule explicit. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo joint shutdown " ++ msg))

private def input : Machine.Tape emptyObs := fun i site =>
  if i < 2 then
    let xs := (if i == 0 then "" else "1").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

private def worker : Budget := ⟨107,4⟩

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Coverage.Transcript.echo bs | bad "read"
  let a := budgets root 92 75
  let reject := Shutdown.Joint.Projection.refute p (fun _ => grant) a input grant 57 19 worker
  let parent := List.replicate 8 (1,false) ++ [(1,true)]
  let work := List.replicate 3 (2,false)
  unless (reject (parent ++ work) 2).isSome do bad "worker fault missing"
  unless (reject (parent ++ work) 1).isNone &&
      (reject (parent ++ work.take 2) 2).isNone do bad "wrong slot or early notification"
  IO.println "Echo ordinary dispatch fault after 9 parent and 3 worker selections"
