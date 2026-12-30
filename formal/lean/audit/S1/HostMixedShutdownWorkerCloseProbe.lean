import HostMixedShutdownWorkerCloseEvaluate
import HostMixedShutdownWorkerFork
import HostMixedShutdownPublicationBudget
import HostTaskRoundWorkerCut

/-! Test both quiet and signalling close, reached either directly
    after the lock or through a further receive on the outer loop. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
open Shutdown.Joint
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo worker " ++ msg))

private def replies (capped : Bool) (status : Int) (failSend : Bool) : Machine.Tape emptyObs := fun i site =>
  if site.call.op == (Duration.SharedEntry.request 7).call.op then
    let r : Host.Reply := ⟨if i < 5 then status else 0,List.replicate 4096 10⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if i < 2 then
    let xs := (if i == 0 || !capped then "" else "1").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if site.call.op == .accept then
    let r : Host.Reply := ⟨7,[]⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if site.call.op == .send then
    let r : Host.Reply := ⟨if failSend then -2 else 1,[]⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

private def trial (p : Schema.Program) (capped : Bool) (status : Int) (failSend : Bool) : IO Unit := do
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 23}
  let req := HostReserve.VC.actual input grant (replies capped status failSend)
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let b : Budget := ⟨350,4⟩
  let m := Publication.model p req req 3 0 19 b
  let d := Interrupt.driver p 3 0 19 b m
  let .one (.running t) := start d v (if capped then 8 else 7) | bad "fork"
  let some (.live 10 parent) := t.tasks.read 1 | bad "listener"
  unless Again.atPC parent == 50 do bad s!"listener PC {Again.atPC parent}"
  let .spawn 14 c _ := m.dispatch parent | bad "spawn"
  let .next w := m.dispatch c | bad "activation"
  unless (Duration.SharedEntry.reply w 7).status == status do bad "admitted reply"
  let waiter : Int := if capped then 1 else 0
  let some g := p.fns[7]? | bad "worker"
  let some (.lock i) := Mutex.Accept.Continuous.locate p b w | bad "lock search"
  let some ticket := Mutex.Accept.Continuous.inspect p b i w | bad "ticket"
  let release := Mutex.Accept.Continuous.back ticket 23
  let some (.add i) := Mutex.Accept.Continuous.locate p b release | bad "counter search"
  unless 2 ≤ i do bad "missing close"
  let some (ctrl,u) := Mutex.Accept.Continuous.run p g b (i-2) release.ctrl release.data.host |
    bad "close cut"
  unless place Raw.machine ctrl.live.stack == 50 do bad "socket close"
  let ready := Mutex.Accept.Buffer.update ticket.node ctrl u
  let last := ctrl.ticks + (if capped then 11 else 10)
  let tight := {b with steps := last}
  let some (.add 2) := Mutex.Accept.Continuous.locate p tight ready | bad "counter index"
  unless Workers.evaluate p tight waiter ready do bad "exact budget"
  let occupied := EchoCounter.put u.calls.live.store 35 (number 0 .U64)
  let changed := {u with calls := HostLive.Machine.put u.calls occupied}
  let wrong := Mutex.Accept.Buffer.update ticket.node ctrl changed
  if Workers.evaluate p {b with steps := last-1} waiter ready ||
      Workers.evaluate p tight (1-waiter) ready ||
      Workers.evaluate p tight waiter {ready with aux := fun _ => none} ||
      Workers.evaluate p tight waiter wrong then bad "invalid close accepted"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless Duration.SharedEntry.Walk.Exit.checked p do bad "source"
  for capped in [false,true] do
    for failSend in [false,true] do
      trial p capped 1 failSend
  IO.println "Echo checked 4 closes at the exact budget and 16 refusals."
