import HostMixedPollingClosed

/-! Force repeated accept errors after fresh and delayed starts.
    At every header check both sides of the exact deadline. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Reader.Limit.Decision
open FirstWrap.Counter.Capacity
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo routes " ++ msg))

private def settings (port limit : String) : Machine.Tape emptyObs := fun n site =>
  let xs := (if n == 0 then port else limit).toUTF8.data.toList
  let r : Host.Reply := if n < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩
    else if n == 2 then ⟨1,[]⟩
    else ⟨if n%2 == 1 then -4095 else -1,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some f := p.fns[10]? | bad "parent"
  unless Minimum.checked p && ready p && Polling.check p do bad "source"
  let some g := p.fns[25]? | bad "accept"
  for broken in [{g with body := some []},{g with intrinsic := none},{g with effects := []},
      {g with ret := .Int .U64}] do
    if Polling.check {p with fns := p.fns.set 25 broken} then bad "accept declaration"
  for i in [23,24,25,26,27,28] do
    let some slot := f.locals[i]? | bad "slot"
    let broken := {f with locals := f.locals.set i {slot with ty := .Int .U16}}
    if Polling.check {p with fns := p.fns.set 10 broken} then bad "temporary type"
  let some body := f.body | bad "body"
  let some stmt := body[21]? | bad "loop"
  let .While head guard inv dec ops flag := stmt.kind | bad "while"
  let some op := ops[0]? | bad "test"
  for i in [:7] do
    let changed := ops.set i {op with site := 90}
    let other := {stmt with kind := .While head guard inv dec changed flag}
    let broken := {f with body := some (body.set 21 other)}
    if Polling.check {p with fns := p.fns.set 10 broken} then bad "body control"
  let worker : Budget := ⟨106,4⟩
  let mut cases := 0
  for (port,limit,cap) in [("","",0),("8","0",0),("65536","-1",0),
      ("","2",2),("7171","1",1),("12q","01234",1234)] do
    let rs := settings port limit
    let a := HostReserve.VC.actual (budgets root 400 400) grant rs
    let .handoff q := Entry.Dispatch.start p a | bad "handoff"
    let rest := Clock.renew p a 0 16 worker
    let m := Response.control p 3 0 16 worker a.budget grant rest
    let .one (.running before) :=
      Coverage.Transcript.Startup.Offset.Alone.start m q (if cap == 0 then 6 else 7)
      | bad "allocation"
    let some (.live 10 entryStart) := before.tasks.read 1 | bad "parent"
    let mut v := entryStart
    let mut t := before
    for i in [:12] do
      let first := cap == 0 && i == 0
      let cost := if first then 16 else Polling.errorCost cap
      let path := (if first then sites else []) ++ Polling.routeTo cap [44]
      let b : Budget := ⟨v.ctrl.ticks+cost,3⟩
      unless Listener.Configured.discover p b f 48 v == some path &&
          (Response.attempt p 3 0 (cost-1) v).isNone do bad "negative cutoff"
      let some (true,w,x) := Response.attempt p 3 0 cost v | bad "negative replay"
      unless x == (if i%2 == 0 then -4095 else -1) && Listener.header w &&
          w.ctrl.ticks == v.ctrl.ticks+cost && w.data.host.world.history.length == i+4 &&
          (store w).locals[22]? == some (number 0 .U64) &&
          (store w).locals[27]? == some (number x .I64) &&
          (store w).locals[28]? == some (bit true) do bad "reply"
      let some after := Tasks.Selection.select m t 1 {} | bad "schedule"
      let some (.live 10 actual) := after.tasks.read 1 | bad "handler"
      unless after.tasks.next == 2 && actual.data.next == 2 &&
          actual.ctrl.ticks == w.ctrl.ticks && (store actual).locals == (store w).locals &&
          Tasks.Selection.readCell after 2 .atomic 3 == some (EchoCounter.word 0) do bad "state"
      t := after
      v := actual
      cases := cases+1
  unless cases == 72 do bad "coverage"
  IO.println "Echo checked 72 consecutive retry transitions across six configurations, rejected 72 short clocks and 17 source mutations."
