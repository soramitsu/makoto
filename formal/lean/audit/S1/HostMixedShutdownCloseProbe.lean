import HostMixedShutdownCloseReady

/-! Run the one-client listener shutdown on both fork replies.
    Check both close answers and the last paid tick through site 68. -/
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

private def tape (answer : Int) : Machine.Tape emptyObs := fun n site =>
  let xs := (if n == 0 then "" else "1").toUTF8.data.toList
  let r : Host.Reply := if n < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩
    else if n == 2 then ⟨1,[]⟩
    else if site.call.op == .netClose then ⟨answer,[]⟩
    else ⟨7,[]⟩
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
  let some body := f.body | bad "body"
  unless Polling.Shutdown.Close.check p && Polling.closeSite p f body do bad "source"
  let worker : Budget := ⟨1,2⟩
  let mut cases := 0
  for answer in ([0,-1] : List Int) do
    let a := HostReserve.VC.actual (budgets root 400 400) grant (tape answer)
    let .handoff q := Entry.Dispatch.start p a | bad "handoff"
    let rest := Clock.renew p a 0 19 worker
    let m := Coverage.Transcript.Startup.Offset.Alone.FirstPair.machineAt p 3 0 19 worker rest a.budget grant
    let .one (.running ready) :=
      Coverage.Transcript.Startup.Offset.Alone.start m q 8 | bad "allocation"
    let some (.live 10 w) := ready.tasks.read 1 | bad "parent"
    let .spawn 14 _ back := m.dispatch w | bad "spawn"
    let .next yes := m.dispatch (back (some 2)) | bad "grant"
    let .next no := m.dispatch (back none) | bad "decline"
    let .atomic 2 3 (.fetchAddWrap _ applyWord) := m.dispatch no | bad "increment"
    let .next joined := m.dispatch (applyWord (EchoCounter.word 0)) | bad "rejoin"
    for v in [yes,joined] do
      let b : Budget := ⟨v.ctrl.ticks+11,3⟩
      let some limit := Listener.Positive.reached v | bad "limit"
      unless limit.cap == 1 && limit.count == 1 do bad "wrong count"
      let some r := Listener.Positive.steps b p f Listener.Positive.exitSites v | bad "exit"
      unless Listener.Positive.readyClose p f r limit && r.ctrl.ticks == v.ctrl.ticks+7 &&
          Listener.Positive.answerAt r limit == answer && sameError r v do bad "before close"
      let some t := Mutex.Accept.runPathAt b p f [65] r | bad "close"
      unless t.ctrl.ticks == r.ctrl.ticks+1 && sameError t v &&
          (store t).locals[44]? == some (number answer .I64) do bad "close status"
      let some u := Listener.Positive.steps b p f Listener.Positive.waitSites t | bad "wait"
      unless Listener.Positive.closedSlots u limit answer && u.ctrl.ticks == b.steps && sameError u v do
        bad "after close"
      let short : Budget := ⟨v.ctrl.ticks+10,3⟩
      unless (Listener.Positive.close p b v).isSome &&
          (Listener.Positive.close p short v).isNone &&
          (Listener.Positive.steps short p f Listener.Positive.waitSites t).isNone do bad "clock"
      cases := cases+1
  unless cases == 4 do bad "coverage"
  IO.println "Echo reached site 68 after four listener closes across both fork replies and both close statuses. Rejected four short clocks."
