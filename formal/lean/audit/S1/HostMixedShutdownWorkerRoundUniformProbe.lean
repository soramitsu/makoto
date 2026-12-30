import HostMixedShutdownWorkerRoundUniform
import HostMixedShutdownWorkerFork
import HostMixedShutdownPublicationBudget
import HostTaskRoundWorkerCut

/-! Follow one line received over three rounds. Compare all
    three measured prefixes, without resetting the worker clock,
    and exercise the two rejected loop entries at each one. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
open Shutdown.Joint
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo round " ++ msg))

private def replies (capped : Bool) : Machine.Tape emptyObs := fun i site =>
  if site.call.op == (Duration.SharedEntry.request 7).call.op then
    let status := if i ≤ 6 then 1 else 0
    let r : Host.Reply := ⟨status,List.replicate site.call.n (if site.call.start == 2 then 10 else 65)⟩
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

private def drain (p : Schema.Program) (g : Schema.Func) (b : Budget)
    (ctrl : Mutex.Accept.WorkerTurn.Config) (mem : Mutex.Accept.WorkerTurn.Mem)
    (len : Nat) : IO Unit := do
  let some (d,u) := Mutex.Accept.Continuous.run p g b 5 ctrl mem | bad "drain"
  unless place Raw.machine ctrl.live.stack == 22 && place Raw.machine d.live.stack == 24 &&
      d.ticks == ctrl.ticks+3 && d.saved.length == ctrl.saved.length &&
      u.calls.live.store.locals[19]? == some (bit true) &&
      u.calls.live.store.locals[5]? == some (number len .Usize) &&
      u.world.history.length == mem.world.history.length do bad "range entry"
  let short := {b with steps := d.ticks-1}
  if (Mutex.Accept.Continuous.run p g short 5 ctrl mem).isSome then bad "short loop"
  let cleared := EchoReceive.put mem.calls.live.store 5 (number 0 .Usize)
  let changed := {mem with calls := HostLive.Machine.put mem.calls cleared}
  if let some (other,_) := Mutex.Accept.Continuous.run p g b 5 ctrl changed then
    if place Raw.machine other.live.stack == 24 then bad "empty prefix"

private def trial (p : Schema.Program) (capped : Bool) : IO Unit := do
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 23}
  let req := HostReserve.VC.actual input grant (replies capped)
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let b : Budget := ⟨900,4⟩
  let m := Publication.model p req req 3 0 19 b
  let d := Interrupt.driver p 3 0 19 b m
  let .one (.running t) := start d v (if capped then 8 else 7) | bad "fork"
  let some (.live 10 parent) := t.tasks.read 1 | bad "listener"
  let .spawn 14 c _ := m.dispatch parent | bad "spawn"
  let some (false,first) := Duration.SharedEntry.receive p b c | bad "first read"
  let some g := p.fns[7]? | bad "worker"
  let mut node := first
  for n in [1,2,3] do
    drain p g b node.ctrl node.data.host n
    unless node.data.host.calls.live.store.locals[6]? == some (number n .U64) do
      bad "round counter"
    let some (.lock i) := Mutex.Accept.Continuous.locate p b node | bad "lock"
    let some ticket := Mutex.Accept.Continuous.inspect p b i node | bad "capture"
    unless ticket.request.got == number 1 .U64 &&
        ticket.request.put == number (if n == 3 then 3 else 0) .U64 &&
        ticket.node.data.host.world.history.length == node.data.host.world.history.length +
          (if n == 3 then 3 else 0) do bad "running totals"
    let released := Mutex.Accept.Continuous.back ticket 23
    let some (ctrl,mem) := Mutex.Accept.Continuous.run p g b 4 released.ctrl released.data.host |
      bad "callback"
    if n < 3 then
      let some (resumedCtrl,newData) := Mutex.Accept.Continuous.run p g b 21 ctrl mem | bad "next read"
      unless resumedCtrl.ticks == ticket.node.ctrl.ticks+42 &&
          newData.world.history.length == mem.world.history.length + 1 do bad "advanced tape"
      node := Mutex.Accept.Buffer.update node resumedCtrl newData
    else
      let waiter : Int := if capped then 1 else 0
      let later := Mutex.Accept.Buffer.update node ctrl mem
      unless Workers.evaluate p b waiter later && Workers.evaluate p b waiter first do
        bad "closed line"
      if Workers.evaluate p b (1-waiter) later then bad "reversed waiter"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless Duration.SharedEntry.Walk.Scan.types p && Duration.SharedEntry.Walk.Exit.checked p &&
      Duration.SharedEntry.statusTypes p && Duration.SharedEntry.Walk.extentTypes p &&
      Duration.layout p && EchoBudget.checked p do bad "source"
  for capped in [false,true] do trial p capped
  IO.println "Echo checked 6 drain entries, 2 completed lines and 14 refusals."
