import HostMixedShutdownPassageFrontierSource
import HostMixedObservationClosed
import HostTaskRoundWorkerCut

/-! Check the adjusted task driver at the refusal and fused-read
    boundaries. The two-turn test below is a prefix control. -/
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
  throw (IO.userError ("Echo frontier " ++ msg))

private def replies (deep : Bool) : Machine.Tape emptyObs := fun i site =>
  if i < 2 then
    let xs := (if i == 0 || !deep then "" else "1").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if site.call.op == .accept then
    let r : Host.Reply := ⟨7,[]⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

private def worker : Budget := ⟨107,4⟩

private def other : Machine.Obs := fun _ _ => [77,23]

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Publication.checked p worker 19 do bad "source"
  unless Coverage.Transcript.Startup.Observation.accepts p do bad "host declarations"
  let some f := p.fns[10]? | bad "missing entry"
  let changed := {f with intrinsic := some (.Host .ChachaSeal)}
  if Coverage.Transcript.Startup.Observation.accepts {p with fns := p.fns.set 10 changed} then bad "deterministic window"
  for (depth,capped) in [(2,false),(3,false),(3,true)] do
    let input := {root with budget := ⟨400,depth⟩,fuel := 512,next := 23}
    let req := HostReserve.VC.actual input grant (replies capped)
    let .handoff v := Entry.Dispatch.start p req | bad "entry"
    let some setup := Publication.readSetup p req v | bad "setup"
    let m := Publication.model p req req depth 0 19 worker
    let d := Interrupt.driver p depth 0 19 worker m
    let .one (.running t) := start d v 6 | bad "launch"
    let some (.live 10 parent) := t.tasks.read 1 | bad "parent"
    unless Again.atPC parent == 25 do bad "initial"
    unless Shutdown.Joint.before p depth 0 19 worker m 2 (Publication.idle t) do bad "prefix"
    let .one (.running u) := start d v 7 | bad "read"
    let some (.live 10 w) := u.tasks.read 1 | bad "listener"
    let expectedPC := if capped then 32 else 50
    let cost := if capped then 7 else 19
    unless setup.cap == (if capped then 1 else 0) && Again.atPC w == expectedPC &&
        w.ctrl.ticks == parent.ctrl.ticks + cost do bad "fused read"
    let retaped := Coverage.Transcript.Startup.Observation.retape other req
    let .handoff alt := Entry.Dispatch.start p retaped | bad "changed observation entry"
    let listener := Interrupt.serviceAt p req depth 0 19 worker
    let changedDriver := Constructor.machine p retaped.budget retaped.oracle
      (Coverage.Transcript.Startup.Observation.lift other listener)
    let .one (.running pool) := start changedDriver alt 7 | bad "changed observation"
    let some (.live 10 changedParent) := pool.tasks.read 1 | bad "changed listener"
    unless changedParent.ctrl.ticks == w.ctrl.ticks && changedParent.data.next == w.data.next &&
        Again.atPC (Coverage.Transcript.Startup.Observation.node emptyObs changedParent) == expectedPC &&
        changedParent.data.host.world.history.length == w.data.host.world.history.length do
      bad "changed observation result"
    for turns in [3,6] do
      let refuse := fun i => i != (if turns == 3 then 23 else 24)
      let a := {req with oracle := refuse}
      let .handoff q := Entry.Dispatch.start p a | bad "allocator"
      let base := Publication.model p a req depth 0 19 worker
      let .one (.exit value) := start (Interrupt.driver p depth 0 19 worker base) q turns
        | bad "refusal"
      unless value == number 2 .U8 do bad "status"
      let transport := Coverage.Transcript.Startup.Observation.retape other a
      let .handoff z := Entry.Dispatch.start p transport | bad "transport"
      let altDriver := Constructor.machine p a.budget a.oracle
        (Coverage.Transcript.Startup.Observation.lift other listener)
      let .one (.exit otherValue) := start altDriver z turns | bad "changed refusal"
      unless otherValue == value do bad "changed status"
  IO.println "Echo checked two fused reads, one capped header and six refusal exits under two observations."
