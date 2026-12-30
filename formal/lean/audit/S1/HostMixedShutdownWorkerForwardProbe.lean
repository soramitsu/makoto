import HostMixedShutdownWorkerForwardGrants
import HostMixedShutdownWorkerFork
import HostMixedShutdownPublicationBudget
import HostTaskRoundWorkerCut

/-! Reproduce the same lock frontier at activation and after a
    positive receive. Check the exact typed count and budget controls. -/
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
  let waiter : Int := if capped then 1 else 0
  let some (exit,q) := Duration.SharedEntry.receive p b c | bad "entered"
  if status ≤ 0 then
    unless exit && q.ctrl.ticks == 17 do bad "closing"
    return
  unless !exit && q.ctrl.ticks == 22 do bad "scanner"
  let some worker := p.fns[7]? | bad "worker"
  let store := q.data.host.calls.live.store
  unless typed p worker store do bad "opening type"
  for (i,expected) in [(5,number status .Usize),(14,number status .Usize),
      (15,number status .Usize),(16,number status .U64),(17,number 0 .U64),(18,bit false)] do
    unless store.locals[i]? == some expected do bad s!"local {i}"
  let some (.lock first) := Mutex.Accept.Continuous.locate p b w | bad "activation lock"
  let some (.lock resumed) := Mutex.Accept.Continuous.locate p b q | bad "scanner lock"
  unless first == resumed + 25 do bad "offset"
  unless Workers.evaluate p b waiter q && Workers.evaluate p b waiter w do bad "retirement"
  if Workers.evaluate p b (1-waiter) q || Workers.accepts p b 0 waiter q ||
      Workers.evaluate p {b with steps := 22} waiter q ||
      (Duration.SharedEntry.receive p {b with steps := 21} c).isSome then
    bad "controls"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless Duration.SharedEntry.statusTypes p && Duration.layout p && Duration.clearEntry p do
    bad "source"
  unless Duration.SharedEntry.Walk.extentTypes p do bad "count types"
  let some g := p.fns[7]? | bad "worker function"
  for i in [14,15] do
    let some slot := g.locals[i]? | bad "count local"
    let changed := {g with locals := g.locals.set i {slot with ty := .Int .U16}}
    if Duration.SharedEntry.Walk.extentTypes {p with fns := p.fns.set 7 changed} then
      bad "mutated declaration"
  for capped in [false,true] do
    for status in ([-1,0,1,2] : List Int) do
      trial p capped status
  IO.println "Echo checked 4 scans, 4 closes, 25 positions per scan and 18 refusals."
