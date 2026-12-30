import HostMixedShutdownWorkerLatestExit
import HostMixedShutdownWorkerTerminalStops
import HostMixedShutdownWorkerTerminalEarlier
import HostMixedShutdownWorkerFork
import HostMixedShutdownPublicationBudget
import HostTaskRoundWorkerCut

/-! Follow a granted child from its real listener handoff. Compare the terminal
    check at every arrival and test the exact clock needed to finish. -/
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

private def replies (capped : Bool) (status : Int) : Machine.Tape emptyObs := fun i site =>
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
    let r : Host.Reply := ⟨1,[]⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

private def trial (p : Schema.Program) (capped : Bool) (status : Int) : IO Unit := do
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 23}
  let req := HostReserve.VC.actual input grant (replies capped status)
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let b : Budget := ⟨250,5⟩
  let m := Publication.model p req req 3 0 19 b
  let d := Interrupt.driver p 3 0 19 b m
  let .one (.running t) := start d v (if capped then 8 else 7) | bad "fork"
  let some (.live 10 parent) := t.tasks.read 1 | bad "listener"
  unless Again.atPC parent == 50 do bad s!"listener PC {Again.atPC parent}"
  let .spawn 14 c _ := m.dispatch parent | bad "spawn"
  let .next w := m.dispatch c | bad "activation"
  unless (Duration.SharedEntry.reply w 7).status == status do bad "admitted reply"
  let some rows := Workers.arrivals p b 1 w | bad "one-lock routes"
  let waiter : Int := if capped then 1 else 0
  unless rows.length == (if status ≤ 0 then 1 else 3) do bad "arrival count"
  unless Workers.completed p b 1 waiter w do bad s!"completion {capped} {status}"
  unless Workers.accepts p b 1 waiter w do bad "latest grant"
  if Workers.accepts p b 1 (1-waiter) w then bad "wrong waiter accepted"
  for e in rows do
    let ticks := e.after.ticks + (if capped then 8 else 7)
    let tight := {b with steps := ticks}
    unless Mutex.Accept.Continuous.Terminal.check p tight waiter e do bad "minimum"
    if Mutex.Accept.Continuous.Terminal.check p {b with steps := ticks-1} waiter e ||
        Mutex.Accept.Continuous.Terminal.check p b (1-waiter) e ||
        Mutex.Accept.Continuous.Terminal.check p b waiter {e with after :=
          {e.after with ticks := e.after.ticks + 1}} then bad "terminal controls"
    for offset in [2,e.before.ctrl.ticks] do
      unless Mutex.Accept.Continuous.Terminal.check p tight waiter (Early.atomic offset e) do
        bad "earlier continuation"
    if Mutex.Accept.Continuous.Terminal.check p tight waiter
        (Early.atomic (e.before.ctrl.ticks+1) e) then bad "negative offset"
    for old in ([0,2^63,2^64-1] : List Int) do
      let after := e.k 35 (EchoCounter.word old)
      let some last := (if capped then Signal.finish p tight after else endAt p tight after) |
        bad "return"
      unless last.ticks == ticks && last.live.fid == 14 && last.saved.isEmpty do
        bad "worker clock"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless Duration.SharedEntry.statusTypes p && Duration.layout p && Duration.clearEntry p do
    bad "source"
  for capped in [false,true] do
    for status in ([-1,0,1,2] : List Int) do
      trial p capped status
  IO.println "Echo checked 16 arrivals, 32 earlier clocks, 48 returns and 64 terminal refusals."
