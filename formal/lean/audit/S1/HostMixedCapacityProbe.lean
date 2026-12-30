import HostMixedCapacityReady
import HostTaskVariableInstall

/-! Exercise the actual parent after both grants. Contrast the
    old fixed-clock service with Configured.install on the same
    inputs. Mutate the decoded setup and tighten each budget. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo capacity " ++ msg))

private def settings (port limit : String) : Machine.Tape emptyObs := fun n site =>
  let xs := (if n == 0 then port else limit).toUTF8.data.toList
  let r : Host.Reply := if n < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩
    else ⟨1,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some g := p.fns[35]? | bad "task_current declaration"
  let some f := p.fns[10]? | bad "main declaration"
  unless Capacity.ready p do bad "source"
  let some (stmt :: rest) := f.body | bad "main body"
  let changed := fun entry => {p with fns := p.fns.set 10 entry}
  for pc in [17,18,19,20,21] do
    if Capacity.ready (changed {f with body := some ((stmt :: rest).set pc stmt)}) then
      bad "control mutation"
  for i in [18,19,20,21,22] do
    let some decl := f.locals[i]? | bad "local"
    if Capacity.ready (changed {f with locals := f.locals.set i {decl with ty := .Int .I64}}) then
      bad "slot mutation"
  for broken in [{g with intrinsic := none},{g with body := some []},
      {g with ret := .Int .I64},{g with effects := []}] do
    if Capacity.ready {p with fns := p.fns.set 35 broken} then bad "task_current mutation"
  let mut bounded := 0
  let mut uncapped := 0
  let mut oldFaults := 0
  let cases : List (String × String × Int) :=
    [("","1",1),("7171","2",2),("65535","65535",65535),("12q","01234",1234),
      ("","0",0),("65536","-1",0),("","",0)]
  for (port,limit,x) in cases do
    let rs := settings port limit
    let z := reference root rs 400
    let .handoff q0 := Entry.Dispatch.start p z | bad "handoff"
    let a := {z with oracle := grant}
    let rest := Clock.renew p a 57 20 ⟨106,4⟩
    let tail := Listener.listener p 3 57 20 rest
    let m := Constructor.machine p a.budget grant tail
    let .one (.running t) := Coverage.Transcript.Startup.Offset.Alone.start m q0 6 | bad "startup"
    let some (.live _ q) := t.tasks.read 1 | bad "main job"
    unless place machine q.ctrl.live.stack == 25 &&
        (store q).locals[3]? == some (number x .U64) do bad s!"site 25 for {port}/{limit}"
    let fresh := Listener.Configured.install p 3 57 20 ⟨106,4⟩ rest
    let fixed := Constructor.machine p a.budget grant fresh
    if q.ctrl.ticks != 38 then
      let .fault .limit := m.dispatch q | bad "legacy clock control"
      oldFaults := oldFaults+1
    let n := q.ctrl.ticks
    let steps := fun k => Listener.Positive.steps ⟨n+k,3⟩ p f
    let some v := steps 2 [25,26] q | bad "capacity test"
    unless (steps 1 [25,26] q).isNone && v.ctrl.ticks == n+2 &&
        place machine v.ctrl.live.stack == (if x == 0 then 27 else 28) &&
        (store v).locals[18]? == some (bit (x == 0)) do bad "arm"
    let mut header := v
    if x == 0 then
      let some u := steps 6 [25,26,27,0,30,31,32] q | bad "no waiter"
      unless (steps 5 [25,26,27,0,30,31,32] q).isNone &&
          (Listener.Positive.identify p ⟨n+7,3⟩ v).isNone &&
          (Listener.Positive.setup p 3 q).isNone &&
          (store u).locals[20]? == some empty do bad "sentinel"
      header := u
      uncapped := uncapped+1
    else
      let some w := Listener.Positive.identify p ⟨n+3,3⟩ v | bad "id"
      let some u := steps 7 [29,0,30,31,32] w | bad "seed"
      unless (Listener.Positive.identify p ⟨n+2,3⟩ v).isNone &&
          (steps 6 [29,0,30,31,32] w).isNone && (store u).locals[20]? == some (number 1 .U64)
          do bad "current"
      let .next actual := fixed.dispatch q | bad "positive service"
      unless actual.ctrl.ticks == u.ctrl.ticks && (store actual).locals == (store u).locals do
        bad "positive result"
      header := u
      bounded := bounded+1
    let tag := if x == 0 then 0 else 1
    unless header.ctrl.ticks == n+(if x == 0 then 6 else 7) && Listener.Positive.header header &&
        (store header).locals[3]? == some (number x .U64) &&
        (store header).locals[19]? == some (number tag .U64) &&
        (store header).locals[21]? == some (number tag .U64) &&
        (store header).locals[22]? == some (number 0 .U64) &&
        header.data.host.world.history == q.data.host.world.history &&
        header.data.next == q.data.next && header.data.stock == q.data.stock do bad "loop"
    let some (.shared (.mutex 1)) := header.aux 12 | bad "mutex"
    let some (.shared (.atomic 2)) := header.aux 17 | bad "counter"
    let .next copy := fixed.dispatch (if x == 0 then q else header) | bad "configured service"
    unless Mutex.Accept.sharedCopy copy && copy.ctrl.ticks == n+(if x == 0 then 19 else 21) do
      bad "service clock"
  unless (bounded,uncapped,oldFaults) == (4,3,6) do bad "counts"
  IO.println "Echo capacity 4 task_current and 3 sentinel paths. Rejected 14 source mutations and 18 short clocks. Configured service reached 7 copies with 6 legacy limit faults."
