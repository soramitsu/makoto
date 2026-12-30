import HostMixedShutdownWorkerFork
import HostMixedShutdownPublicationBudget
import HostTaskRoundWorkerCut

/-! Follow a granted child from its real listener handoff. Test both
    capacities, no-data replies and the unsigned wrap boundary. -/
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
    let r : Host.Reply := ⟨status,List.replicate 4096 90⟩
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
  else Rounds.oneByte i site

private def trial (p : Schema.Program) (capped : Bool) (status : Int) : IO Unit := do
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 23}
  let req := HostReserve.VC.actual input grant (replies capped status)
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let b : Budget := ⟨if capped then 28 else 27,3⟩
  let m := Publication.model p req req 3 0 19 b
  let d := Interrupt.driver p 3 0 19 b m
  let .one (.running t) := start d v (if capped then 8 else 7) | bad "fork"
  let some (.live 10 parent) := t.tasks.read 1 | bad "listener"
  unless Again.atPC parent == 50 do bad s!"listener PC {Again.atPC parent}"
  let .spawn 14 c _ := m.dispatch parent | bad "spawn"
  let .next w := m.dispatch c | bad "activation"
  unless (Duration.SharedEntry.reply w 7).status == status do bad "admitted reply"
  let some (.add 21) := locate p b w | bad "first operation"
  let .atomic 2 3 (.fetchAddWrap one again) := m.dispatch w | bad "fetch-add"
  unless one == EchoCounter.word 1 do bad "addend"
  for old in ([0,2^63,2^64-1] : List Int) do
    let after := again (EchoCounter.word old)
    unless (store after).locals[35]? == some (EchoCounter.word old) &&
        after.ctrl.ticks == 20 do bad "continuation"
    let short := Publication.model p req req 3 0 19 {b with steps := b.steps-1}
    if capped then
      let .fault .invalid := m.dispatch after | bad "notification path"
      unless (Signal.finish p b after).isSome do bad "notification"
      if (Signal.finish p {b with steps := b.steps-1} after).isSome then bad "short notification"
    else
      let .ret _ := m.dispatch after | bad "return"
      if let .ret _ := short.dispatch after then bad "early return"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless Duration.SharedEntry.statusTypes p && Duration.layout p && Duration.clearEntry p do
    bad "source"
  for capped in [false,true] do
    for status in ([-1,0] : List Int) do
      trial p capped status
  IO.println "Echo checked four listener grants and twelve worker retirements."
