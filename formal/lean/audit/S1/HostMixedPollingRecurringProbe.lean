import HostMixedPollingRecurring

/-! Interleave grant, refusal and error responses on the actual
    installed parent. Check the old status and counter receipts
    across each launch and every retry. -/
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
    else if site.call.op == .netClose then ⟨if n%3 == 0 then 0 else -1,[]⟩
    else ⟨if n%4 == 0 then -1 else Int.ofNat (n+100),[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Polling.check p && Polling.suffix p && Polling.supports p && Polling.closing p do bad "source"
  let worker : Budget := ⟨1,2⟩
  let mut launchTotal := 0
  let mut retryTotal := 0
  let mut failureTotal := 0
  for (limit,cap) in [("",0),("42",42)] do
    let a := HostReserve.VC.actual (budgets root 400 400) grant (tape limit)
    let .handoff q := Entry.Dispatch.start p a | bad "handoff"
    let rest := Clock.renew p a 0 19 worker
    let m := Coverage.Transcript.Startup.Offset.Alone.FirstPair.machineAt p 3 0 19 worker rest a.budget grant
    let .one (.running ready) :=
      Coverage.Transcript.Startup.Offset.Alone.start m q (if cap == 0 then 6 else 7)
      | bad s!"allocation {cap}"
    let some (.live 10 first) := ready.tasks.read 1 | bad "parent"
    let mut v := first
    let mut currentCount : Nat := 0
    let mut hadRefusal := false
    for _ in [:16] do
      let .next w := m.dispatch v | bad "dispatch read"
      for i in [35,38,40,41,42,43] do
        unless (store w).locals[i]? == (store v).locals[i]? do bad "changed receipt"
      unless (w.aux 38).isSome == hadRefusal do bad "lost record"
      if Listener.header w then
        unless w.ctrl.ticks == v.ctrl.ticks + Polling.errorCost cap &&
            (store w).locals[22]? == some (number currentCount .U64) do bad "retry"
        retryTotal := retryTotal+1
        v := w
      else
        currentCount := currentCount+1
        launchTotal := launchTotal+1
        unless Mutex.Accept.sharedCopy w && (store w).locals[22]? == some (number currentCount .U64) do
          bad "copy"
        let some (_,socket) := Listener.Configured.Reply.Refusal.inspect p w | bad "close input"
        let .spawn 14 child back := m.dispatch w | bad "offer"
        unless (store child).locals[0]? == some (number socket .I64) do bad "wrong child"
        if currentCount%3 == 1 then
          let .next yes := m.dispatch (back (some (currentCount+1))) | bad "grant"
          unless Listener.header yes && yes.ctrl.ticks == w.ctrl.ticks+9 &&
              (store yes).locals == (store w).locals && (yes.aux 38).isSome == hadRefusal do
            bad "grant state"
          v := yes
        else
          let .next no := m.dispatch (back none) | bad "refusal"
          let .atomic 2 3 (.fetchAddWrap amount applyWord) := m.dispatch no | bad "close"
          let old : Int := if currentCount%2 == 0 then 18446744073709551615 else 17
          let .next t := m.dispatch (applyWord (EchoCounter.word old)) | bad "increment"
          unless Listener.header t && t.ctrl.ticks == w.ctrl.ticks+13 &&
              (t.aux 38).isSome && amount == EchoCounter.word 1 &&
              (store t).locals[42]? == some (EchoCounter.word old) &&
              (store t).locals[43]? == some (EchoCounter.word old) &&
              (store t).locals[40]? == (store t).locals[41]? &&
              t.data.host.world.history.length == w.data.host.world.history.length+1 do
            bad "refusal state"
          failureTotal := failureTotal+1
          hadRefusal := true
          v := t
  unless retryTotal > 0 && failureTotal > 0 && launchTotal > failureTotal && launchTotal+retryTotal == 32 do bad "coverage"
  IO.println s!"Echo recurring poll checked {launchTotal} launches, {failureTotal} refusals and {retryTotal} retries with prior receipts."
