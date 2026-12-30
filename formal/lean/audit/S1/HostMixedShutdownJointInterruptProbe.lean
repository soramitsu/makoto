import HostMixedShutdownJointInterruptTrace
import HostTaskRoundWorkerCut

/-! Checked task paths for the same worker schedule that can fault
    in the ordinary driver, and for a genuinely blocked listener. -/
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

open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Raw.decodeAll bs | bad "read"
  let caller := budgets root 92 75
  let req := HostReserve.VC.actual caller grant input
  let service := Both.fromPolicy (fun _ => grant) caller
  let worker : Budget := ⟨107,4⟩
  let one : Signal.Choice := .select 1 false
  let work := List.replicate 3 (Signal.Choice.select 2 false) ++ [Signal.Choice.signal 2]
  let start := List.replicate 8 one ++ [Signal.Choice.select 1 true]
  let wait := start ++ List.replicate 5 one
  let turns := fun (ks : List Signal.Choice) => ks.mapIdx fun n k => (n+13,k)
  let run := Shutdown.Joint.Interrupt.finish p req service 57 20 worker
  let direct := start ++ work ++ List.replicate 4 one
  let late := wait ++ work ++ List.replicate 3 one
  for ks in [direct,late] do
    let some endAt := run (turns ks) | bad "scheduler path"
    unless Tasks.Selection.readCell endAt.pool 2 .atomic 3 == some (EchoCounter.word 1) do
      bad "worker increment"
    let some (.done 14 _) := endAt.pool.tasks.read 2 | bad "worker return"
  unless (run (turns (wait ++ [one]))).isNone && (run (turns (start ++ work.take 3 ++
      [Signal.Choice.signal 1]))).isNone do bad "unsupported wake"
  let .handoff first := Entry.Dispatch.start p req | bad "handoff"
  let m := Shutdown.Joint.Projection.model p req service 57 20 worker
  let some before := Shutdown.Joint.Interrupt.trace p 3 57 20 worker m
      (Signal.fresh first) (turns (wait ++ work.take 3)) | bad "before race"
  unless before.main.wait == .park none do bad "listener not waiting"
  let cancel := Shutdown.Joint.Interrupt.cancelled
  let some posted := Signal.notify p worker m before 2 | bad "first worker"
  let some stopped := Signal.notify p worker m (cancel before) 2 | bad "first cancellation"
  unless stopped.main.permit do bad "following permit"
  let codes := Listener.Positive.codes
  for (j,x) in [(cancel posted,codes.ok),(stopped,codes.cancelled)] do
    let b := Shutdown.Joint.clock 3 57 20 j
    let some u := Signal.resume p b j | bad "wake"
    let some (.live 10 v) := u.pool.tasks.read 1 | bad "parent"
    unless Again.atPC v == 68 && (store v).locals[48]? == some x &&
        (store v).locals[49]? == some x && u.main.cancelled &&
        (Signal.resume p b u).isNone do bad "wrong or repeated wake"
  IO.println "Echo worker, blocked listener, and both cancellation orders passed."
