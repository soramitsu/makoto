import HostMixedPollingClose

/-! Validate the launch and close guards at both fork outcomes,
    including the minimum worker budget and a blocked destination. -/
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

private def settings (port limit : String) (retry : Nat) : Machine.Tape emptyObs := fun n site =>
  let xs := (if n == 0 then port else limit).toUTF8.data.toList
  let r : Host.Reply := if n < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩
    else if n == 2 then ⟨1,[]⟩
    else if n < retry+3 then ⟨if n%2 == 1 then -4095 else -1,[]⟩
    else if site.call.op == .netClose then ⟨0,[]⟩ else ⟨7,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some f := p.fns[10]? | bad "parent"
  unless Polling.supports p && Polling.closing p do bad "source"
  for i in [40,41,42,43] do
    let some slot := f.locals[i]? | bad "slot"
    let broken := {f with locals := f.locals.set i {slot with ty := .Int .U16}}
    if Polling.closing {p with fns := p.fns.set 10 broken} then bad "close type"
  let some body := f.body | bad "body"
  let some stmt := body[21]? | bad "loop"
  let .While head guard inv dec ops flag := stmt.kind | bad "while"
  let some op := ops[0]? | bad "test"
  for i in [10:17] do
    let changed := ops.set i {op with site := 90}
    let other := {stmt with kind := .While head guard inv dec changed flag}
    let broken := {f with body := some (body.set 21 other)}
    if Polling.supports {p with fns := p.fns.set 10 broken} then bad "body control"
  let worker : Budget := ⟨1,2⟩
  let mut cases := 0
  for (port,limit,cap) in [("","",0),("8","0",0),("65536","-1",0),
      ("","2",2),("7171","1",1),("12q","01234",1234)] do
    for retry in [0,3] do
      let rs := settings port limit retry
      let a := HostReserve.VC.actual (budgets root 400 400) grant rs
      let .handoff q := Entry.Dispatch.start p a | bad "handoff"
      let rest := Clock.renew p a 0 19 worker
      let m := Coverage.Transcript.Startup.Offset.Alone.FirstPair.machineAt p 3 0 19 worker rest a.budget grant
      let .one (.running before) :=
        Coverage.Transcript.Startup.Offset.Alone.start m q (if cap == 0 then 6 else 7)
        | bad "allocation"
      let mut t := before
      for _ in [:retry] do
        let some after := Tasks.Selection.select m t 1 {} | bad "schedule"
        t := after
      let some (.live 10 v) := t.tasks.read 1 | bad "parent"
      let some (false,w,7) := Response.attempt p 3 0 19 v | bad "socket"
      let b : Budget := ⟨w.ctrl.ticks+5,3⟩
      let some (u,c) := Listener.Configured.send p b worker w | bad "launch"
      unless Listener.Configured.Reply.source w && u.ctrl.ticks == w.ctrl.ticks+5 &&
          (store c).locals[0]? == some (number 7 .I64) &&
          (store c).locals[3]? == some (number (waiter cap) .U64) do bad "child"
      for small in [⟨0,2⟩,⟨1,1⟩] do
        if (Listener.Configured.send p b small w).isSome then bad "worker budget"
      let blocked := {w with aux := setSlot w.aux 35 (some (.record 3 []))}
      if (Listener.Configured.send p b worker blocked).isSome then bad "busy slot"
      let some (_,7) := Listener.Configured.Reply.Refusal.inspect p w | bad "close input"
      let .spawn 14 _ back := m.dispatch w | bad "spawn"
      let .next yes := m.dispatch (back (some 2)) | bad "grant"
      unless Listener.header yes && yes.ctrl.ticks == w.ctrl.ticks+9 do bad "grant clock"
      let .next no := m.dispatch (back none) | bad "decline"
      let .atomic 2 3 (.fetchAddWrap amount applyWord) := m.dispatch no | bad "increment"
      unless amount == EchoCounter.word 1 do bad "amount"
      let .next joined := m.dispatch (applyWord (EchoCounter.word 0)) | bad "rejoin"
      unless Listener.header joined && joined.ctrl.ticks == w.ctrl.ticks+13 &&
          (store joined).locals[43]? == some (EchoCounter.word 0) &&
          joined.data.host.world.history.length == w.data.host.world.history.length+1 do bad "receipt"
      cases := cases+1
  unless cases == 12 do bad "coverage"
  IO.println "Echo checked both fork outcomes at 12 launches, rejected 24 worker budgets, 12 slot conflicts and 11 source mutations."
