import HostTypedDurationMeasured
import HostMixedShutdownJointInterruptTrace
import HostTaskRoundWorkerCut

/-! Check both alternatives on the actual parked listener, then
    measure tight deadlines on its ordinary task projection. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous Shutdown.Joint
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo deadlines " ++ msg))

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
  let some p := Raw.decodeAll (← IO.FS.readBinFile file).data.toList | bad "read"
  let caller := budgets root 92 75
  let req := HostReserve.VC.actual caller grant input
  let service := Both.fromPolicy (fun _ => grant) caller
  let worker : Budget := ⟨107,4⟩
  let one := Signal.Choice.select 1 false
  let path := List.replicate 8 one ++ [Signal.Choice.select 1 true] ++
    List.replicate 5 one ++ List.replicate 3 (Signal.Choice.select 2 false)
  let .handoff first := Entry.Dispatch.start p req | bad "handoff"
  let m := Shutdown.Joint.Projection.model p req service 57 20 worker
  let some waitingPool := Shutdown.Joint.Interrupt.trace p 3 57 20 worker m
      (Signal.fresh first) (path.mapIdx fun i k => (i+13,k)) | bad "listener"
  unless waitingPool.main.wait == .park none do bad "waiting"
  let base := Shutdown.Joint.Interrupt.driver p 3 57 20 worker m
  let answers := Deadlines.replies base p worker
  let some (.live 10 v) := waitingPool.pool.tasks.read 1 | bad "parent"
  let some [wake,stopped] := answers.host v | bad "reply count"
  let code := Listener.Positive.codes
  for (q,x) in [(wake,code.ok),(stopped,code.cancelled)] do
    unless Again.atPC q == 68 && (store q).locals[48]? == some x &&
      (store q).locals[49]? == some x do bad "reply value"
  let some posted := Signal.notify p worker m waitingPool 2 | bad "worker"
  for (pool,cost) in [(waitingPool.pool,5),(posted.pool,4)] do
    let check := fun n => judge base answers (fun v => v == number 0 .U8) n (.running pool)
    for n in [0:7] do
      let some answer := check n | bad "missing reply"
      unless answer == decide (cost ≤ n) do bad s!"deadline {cost} at {n}"
    unless judge base answers (fun v => v == number 1 .U8) cost (.running pool) ==
      some false do bad "changed return"
    unless (judge base closed (fun _ => true) 1 (.running pool)).isNone do bad "missing replies"
  IO.println "Echo deadlines 5 and 4 passed 14 budgets, both listener replies, two changed results and two missing answer tables."
