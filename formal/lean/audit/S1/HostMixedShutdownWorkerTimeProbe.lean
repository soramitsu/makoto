import HostMixedShutdownWorkerSingle
import HostMixedShutdownWorkerFork
import HostMixedShutdownPublicationBudget
import HostTaskRoundWorkerCut

/-! Follow a granted child from its real listener handoff. Test both
    capacities, line feeds and saturating statistics. -/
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

private def replies (capped : Bool) (status : Int) (locks : Nat) : Machine.Tape emptyObs := fun i site =>
  if site.call.op == (Duration.SharedEntry.request 7).call.op then
    let r : Host.Reply := ⟨if i < 3+2*locks then status else 0,List.replicate 4096 10⟩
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

private def trial (p : Schema.Program) (capped : Bool) (status : Int) (locks : Nat) : IO Unit := do
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 23}
  let req := HostReserve.VC.actual input grant (replies capped status locks)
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
  let some rows := Workers.arrivals p b locks w | bad "worker routes"
  unless rows.length == 3^locks do bad "clock combinations"
  if (Workers.arrivals p b (locks-1) w).isSome then bad "insufficient lock budget"
  let some (last,total) := Early.longest p b locks w | bad "latest route"
  unless total == locks do bad "wrong number of locks"
  if (Early.longest p b (locks-1) w).isSome then bad "short latest route"
  let times := rows.map (·.after.ticks)
  for offset in List.range (2*locks+1) do
    unless times.contains (last.after.ticks - offset) do bad "missing callback time"
  for e in rows do
    unless e.after.ticks ≤ last.after.ticks && last.after.ticks ≤ e.after.ticks + 2*locks do
      bad "extra callback time"
    for old in ([0,2^64-1] : List Int) do
      let after := e.k 35 (EchoCounter.word old)
      if capped then
        let .fault .invalid := m.dispatch after | bad "signal action"
        unless (Signal.finish p b after).isSome do bad "notify"
      else
        let .ret _ := m.dispatch after | bad "return"
  if locks > 1 then return
  let some (.lock n) := locate p b w | bad "lock site"
  let some d := Mutex.Accept.Continuous.inspect p b n w | bad "lock request"

  let some shorter := Mutex.Accept.Continuous.inspect p {b with steps := d.node.ctrl.ticks + 27} n w | bad "minimum"
  if (Mutex.Accept.Continuous.inspect p {b with steps := d.node.ctrl.ticks + 26} n w).isSome then
    bad "too short"
  unless shorter.node.ctrl.ticks == d.node.ctrl.ticks do bad "changed arrival"
  let budget := Mutex.Accept.Nested.After.PostCount.allowance b d.node
  for (rx,tx) in ([(0,0),(2^64-1,0),(2^64-1,2^64-1)] : List (Int × Int)) do
    let .ok (_,receipt) := pay p budget d.request (EchoLock.stats rx tx) | bad "callback"
    let some ticks := Calls.word receipt | bad "report"
    let u := Mutex.Accept.Continuous.back d ticks
    let expected := if rx == 0 then 23 else if tx == 0 then 22 else 21
    unless ticks == expected && u.ctrl.ticks == d.node.ctrl.ticks + 1 + ticks do
      bad "callback clock"
    let some (.add 21) := locate p b u | bad "post-lock close"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless Duration.SharedEntry.statusTypes p && Duration.layout p && Duration.clearEntry p do
    bad "source"
  for capped in [false,true] do
    for status in ([1,2] : List Int) do
      trial p capped status 1
    trial p capped 1 2
  IO.println "Echo checked six grants, twelve callbacks and sixty retirements and all latest-route times."
