import HostMixedPollingBoundary

/-! Resume after both fork responses, retry, and then accept.
    Exercise the U64 saturation boundary with a seeded count. -/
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

private def tape (limit : String) : Machine.Tape emptyObs := fun n site =>
  let xs := (if n == 0 then "" else limit).toUTF8.data.toList
  let r : Host.Reply := if n < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩
    else if n == 2 then ⟨1,[]⟩
    else if site.call.op == .netClose then ⟨0,[]⟩
    else ⟨if n == 3 then 7 else if n < 6 then -1 else 9,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

private def sameError (v w : Mutex.Start) : Bool :=
  match v.aux 38,w.aux 38 with
  | none,none | some (.record 3 []),some (.record 3 []) => true
  | _,_ => false

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some f := p.fns[10]? | bad "parent"
  unless Polling.check p && Polling.suffix p && Polling.supports p && Polling.closing p do bad "source"
  let worker : Budget := ⟨1,2⟩
  let mut cases := 0
  let mut retries := 0
  let mut stops := 0
  for (limit,cap) in [("",0),("1",1),("2",2),("7171",7171)] do
    let a := HostReserve.VC.actual (budgets root 400 400) grant (tape limit)
    let .handoff q := Entry.Dispatch.start p a | bad "handoff"
    let rest := Clock.renew p a 0 19 worker
    let m := Coverage.Transcript.Startup.Offset.Alone.FirstPair.machineAt p 3 0 19 worker rest a.budget grant
    let .one (.running ready) :=
      Coverage.Transcript.Startup.Offset.Alone.start m q (if cap == 0 then 7 else 8)
      | bad s!"allocation {cap}"
    let some (.live 10 w) := ready.tasks.read 1 | bad "parent"
    let .spawn 14 _ back := m.dispatch w | bad "spawn"
    let .next yes := m.dispatch (back (some 2)) | bad "grant"
    let .next no := m.dispatch (back none) | bad "decline"
    let .atomic 2 3 (.fetchAddWrap _ applyWord) := m.dispatch no | bad "increment"
    let .next joined := m.dispatch (applyWord (EchoCounter.word 0)) | bad "rejoin"
    for (v0,k) in [(yes,2),(joined,1)] do
      unless (store v0).locals[22]? == some (number 1 .U64) do bad "count"
      if cap == 1 then
        let some limit := Listener.Positive.reached v0 | bad "missing limit"
        unless limit.cap == 1 && limit.count == 1 do bad "target"
        unless (Response.attempt p 3 0 19 v0).isNone do bad "accept beyond limit"
        let short : Budget := ⟨v0.ctrl.ticks+10,3⟩
        unless (Listener.Positive.close p short v0).isNone do bad "short shutdown"
        let .next waiting := m.dispatch v0 | bad "close listener"
        unless waiting.ctrl.ticks == v0.ctrl.ticks+11 && place Raw.machine waiting.ctrl.live.stack == 68 &&
            waiting.data.host.world.history.length == v0.data.host.world.history.length+1 &&
            sameError waiting v0 do bad "after close"
        let .atomic 2 3 (.load _) := m.dispatch waiting | bad "poll"
        stops := stops+1
        continue
      unless (Listener.Positive.reached v0).isNone do bad "early stop"
      let counts := if cap == 0 then [1,EchoCounter.ceiling-1,EchoCounter.ceiling] else [1]
      for total in counts do
        let mut v := if total == 1 then v0 else
          Mutex.movedTo v0 v0.ctrl {store v0 with locals := (store v0).locals.set 22 (number total .U64)}
        for _ in [:k] do
          let n := Polling.errorCost cap
          if (Response.attempt p 3 0 (n-1) v).isSome then bad "early retry"
          let some (true,u,-1) := Response.attempt p 3 0 n v | bad "retry"
          unless u.ctrl.ticks == v.ctrl.ticks+n && Listener.header u && sameError u v0 &&
              (store u).locals[22]? == some (number total .U64) do bad "lost count"
          v := u
          retries := retries+1
        let cost := Polling.socketCost cap
        let sites := Polling.routeTo cap (Polling.Count.counterPath total)
        let b : Budget := ⟨v.ctrl.ticks+cost,3⟩
        unless Listener.Configured.discover p b f 41 v == some sites &&
            (Response.attempt p 3 0 (cost-1) v).isNone do bad "cost"
        let some (false,u,9) := Response.attempt p 3 0 cost v | bad "socket"
        unless u.ctrl.ticks == v.ctrl.ticks+cost && sameError u v0 &&
            (store u).locals[22]? == some (number (EchoCounter.increment total) .U64) &&
            (store u).locals[27]? == some (number 9 .I64) && Mutex.Accept.sharedCopy u do bad "reply"
        let .spawn 14 _ _ := m.dispatch u | bad "second fork"
        cases := cases+1
  unless cases == 10 && retries == 15 && stops == 2 do bad "coverage"
  IO.println "Echo checked two shutdowns, 15 retries and 10 later accepts after grants and refusals, including the two highest U64 counts. Rejected 27 short clocks."
