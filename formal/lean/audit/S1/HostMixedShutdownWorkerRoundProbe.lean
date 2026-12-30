import HostMixedShutdownWorkerRoundContinue
import HostMixedShutdownWorkerFork
import HostMixedShutdownPublicationBudget
import HostTaskRoundWorkerCut

/-! An actual incomplete line reaches a second read with the
    retained prefix. Exercise positive and nonpositive replies
    and inject both loop limits before the next iteration. -/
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

private def replies (capped : Bool) (positive : Bool) : Machine.Tape emptyObs := fun i site =>
  if site.call.op == (Duration.SharedEntry.request 7).call.op then
    let status := if site.call.start == 0 || (positive && site.call.start == 1) then 1 else 0
    let r : Host.Reply := ⟨status,List.replicate site.call.n 65⟩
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

private def trial (p : Schema.Program) (capped : Bool) (positive : Bool) : IO Unit := do
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 23}
  let req := HostReserve.VC.actual input grant (replies capped positive)
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let b : Budget := ⟨600,4⟩
  let m := Publication.model p req req 3 0 19 b
  let d := Interrupt.driver p 3 0 19 b m
  let .one (.running t) := start d v (if capped then 8 else 7) | bad "fork"
  let some (.live 10 parent) := t.tasks.read 1 | bad "listener"
  unless Again.atPC parent == 50 do bad s!"listener PC {Again.atPC parent}"
  let .spawn 14 c _ := m.dispatch parent | bad "spawn"
  let .next w := m.dispatch c | bad "activation"
  unless (Duration.SharedEntry.reply w 7).status == 1 do bad "admitted reply"
  let waiter : Int := if capped then 1 else 0
  let some g := p.fns[7]? | bad "worker"
  let some (.lock i) := Mutex.Accept.Continuous.locate p b w | bad "lock search"
  let some ticket := Mutex.Accept.Continuous.inspect p b i w | bad "ticket"
  let q := ticket.node
  let atLock := q.ctrl.ticks
  unless ticket.request.got == number 1 .U64 && ticket.request.put == number 0 .U64 &&
      q.data.host.calls.live.store.locals[18]? == some (bit false) do bad "incomplete line"
  let release := Mutex.Accept.Continuous.back ticket 23
  let some (ctrl,mem) := Mutex.Accept.Continuous.run p g b 4 release.ctrl release.data.host |
    bad "resume"
  unless ctrl.ticks == atLock+25 && place Raw.machine ctrl.live.stack == 3 &&
      mem.calls.live.store.locals[6]? == some (number 1 .U64) &&
      mem.calls.live.store.locals[5]? == some (number 1 .Usize) do bad "loop header"
  let cases := [(0,if positive then 21 else 15,if positive then 42 else 37),(1,4,27),(2,9,32)]
  for (mode,steps,clock) in cases do
    let s := mem.calls.live.store
    let store := if mode == 1 then EchoReceive.put s 6 (number 1000000 .U64)
      else if mode == 2 then EchoReceive.put s 5 (number 4096 .Usize) else s
    let data := {mem with calls := HostLive.Machine.put mem.calls store}
    let some (d,u) := Mutex.Accept.Continuous.run p g b steps ctrl data | bad s!"round {mode}"
    let reading := mode == 0 && positive
    unless d.ticks == atLock + clock && place Raw.machine d.live.stack == (if reading then 22 else 50) &&
        u.world.history.length == mem.world.history.length + (if mode == 0 then 1 else 0) &&
        u.calls.live.store.locals[6]? == some (number (if mode == 1 then 1000000 else 2) .U64) do
      bad s!"cursor {mode} {d.ticks-atLock} {place Raw.machine d.live.stack}"
    if reading then
      unless u.calls.live.store.locals[5]? == some (number 2 .Usize) &&
          u.calls.live.store.locals[16]? == some (number 1 .U64) &&
          u.calls.live.store.locals[17]? == some (number 0 .U64) do bad "re-entry"
    let later := Mutex.Accept.Buffer.update q d u
    unless Workers.evaluate p b waiter later do bad "retirement"
    if Workers.evaluate p b (1-waiter) later then bad "wrong waiter"
    let short := {b with steps := d.ticks-1}
    if (Mutex.Accept.Continuous.run p g short steps ctrl data).isSome then bad "short clock"
  unless Workers.evaluate p b waiter q do bad "original lock"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless Duration.SharedEntry.Walk.Exit.checked p && Duration.SharedEntry.statusTypes p &&
      Duration.SharedEntry.Walk.extentTypes p && Duration.layout p do bad "source"
  for capped in [false,true] do
    for positive in [false,true] do trial p capped positive
  IO.println "Echo checked 4 later reads, 8 injected limits and 24 refusals."
