import HostMixedCapacityRoutes
import HostCellOptionResumed
import HostMixedCapacityOutcomes
import HostMixedFirstTogether

/-! Use the actual handoff, then follow denied and successful
    accepts at both capacity choices. Check both scheduler
    outcomes. Expose fallback by giving it a distinct action. -/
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
    else ⟨7,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Minimum.checked p && FirstWrap.Counter.Capacity.ready p do bad "source"
  let worker : Budget := ⟨106,4⟩
  let mut waiting := 0
  let mut negatives := 0
  let mut chosen := 0
  let mut late := 0
  let cases := [("","",false),("8","",false),("65536","-1",false),
    ("","2",true),("7171","2",true),("12q","01234",true)]
  for (port,limit,waitingOn) in cases do
    for retry in [0,1,4,12] do
      let rs := settings port limit retry
      let a := HostReserve.VC.actual (budgets root 400 400) grant rs
      let .handoff q := Entry.Dispatch.start p a | bad "handoff"
      let rest := Clock.renew p a 57 20 worker
      let old := Response.control p 3 57 20 worker a.budget grant rest
      let m := Constructor.machine p a.budget grant
        (FirstWrap.serving p a 3 57 20 worker .resuming)
      let short := fun slice => Response.control p 3 0 slice worker a.budget grant
        {rest with dispatch := fun _ => .fault .invalid}
      let .one (.running before) := Coverage.Transcript.Startup.Offset.Alone.start m q 6
        | bad "allocation"
      let some (.live 10 first) := before.tasks.read 1 | bad "parent"
      unless first.ctrl.ticks == q.ctrl.ticks+10 && 38 ≤ first.ctrl.ticks do bad "bound"
      let mut t := before
      let mut v := first
      if waitingOn then
        let .fault .limit := (short 6).dispatch v | bad "task limit"
        let .next u := (short 7).dispatch v | bad "task clock"
        unless u.ctrl.ticks == v.ctrl.ticks+7 do bad "task tick"
        let some after := Tasks.Selection.select m t 1 {} | bad "task turn"
        t := after
        v := u
        waiting := waiting+1
      for i in [:retry+1] do
        let some (flag,w,x) := Response.attempt p 3 57 20 v | bad s!"read {i} {port}/{limit}"
        unless flag == (i < retry) && x == (if i < retry then (if i%2 == 0 then -4095 else -1)
            else 7) && w.data.host.world.history.length == 4+i do bad s!"reply {x} {flag}"
        let cost := w.ctrl.ticks-v.ctrl.ticks
        unless (Response.attempt p 3 0 (cost-1) v).isNone do bad "short read"
        let .fault .invalid := (short (cost-1)).dispatch v | bad "read fallback"
        let .next exactRead := (short cost).dispatch v | bad "paid read"
        unless exactRead.ctrl.ticks == w.ctrl.ticks do bad "read clock"
        let some after := Tasks.Selection.select m t 1 {} | bad "read dispatch"
        let some (.live 10 actual) := after.tasks.read 1 | bad "dispatched parent"
        unless (store actual).locals == (store w).locals && actual.ctrl.ticks == w.ctrl.ticks &&
            actual.data.next == 2 && after.tasks.next == 2 &&
            Tasks.Selection.readCell after 2 .atomic 3 == some (EchoCounter.word 0)
          do bad "reply state"
        if flag then
          unless Listener.header actual do bad "missing retry"
          negatives := negatives+1
        t := after
        v := actual
      unless Mutex.Accept.sharedCopy v do bad "offer"
      let .fault .invalid := (short 4).dispatch v | bad "launch fallback"
      let .spawn 14 _ _ := (short 5).dispatch v | bad "launch clock"
      for yes in [false,true] do
        let some fork := Tasks.Selection.select m t 1 {grant := yes} | bad "fork"
        let some (.live 10 parent) := fork.tasks.read 1 | bad "resumed"
        unless parent.ctrl.ticks == v.ctrl.ticks+5 &&
            Tasks.Selection.readCell fork 2 .atomic 3 == some (EchoCounter.word 0)
          do bad "resumed state"
        if yes then
          let some (.live 14 child) := fork.tasks.read 2 | bad "worker"
          unless child.ctrl.ticks == 0 && (store child).locals[0]? == some (number 7 .I64)
            do bad "worker argument"
        else
          unless (fork.tasks.read 2).isNone do bad "unexpected worker"
        unless place machine parent.ctrl.live.stack == 55 do bad "resume site"
        if port != "" || limit != "" then
          let .fault .limit := old.dispatch parent | bad "missing late control"
          late := late+1
        let some back := Tasks.Selection.select m fork 1 {} | bad "parent return"
        let some (.live 10 resumed) := back.tasks.read 1 | bad "restored caller"
        unless resumed.ctrl.ticks == parent.ctrl.ticks+4 &&
            place machine resumed.ctrl.live.stack == (if yes then 32 else 61) &&
            resumed.data.next == parent.data.next &&
            resumed.data.host.world.history == parent.data.host.world.history &&
            (back.tasks.read 2).isSome == yes do bad "return state"
        if yes then
          let some running := Tasks.Selection.select m fork 2 {} | bad "worker turn"
          let some (.live 14 w) := running.tasks.read 2 | bad "worker entry"
          unless w.ctrl.ticks == 1 && w.ctrl.live.fid == 7 do bad "worker call"
          let some left := Tasks.Selection.select m back 2 {} | bad "parent then worker"
          let some right := Tasks.Selection.select m running 1 {} | bad "worker then parent"
          for result in [left,right] do
            let some (.live 10 p') := result.tasks.read 1 | bad "joint parent"
            let some (.live 14 w') := result.tasks.read 2 | bad "joint worker"
            unless result.tasks.next == 3 && result.cells.next == 3 &&
                p'.ctrl.ticks == resumed.ctrl.ticks && w'.ctrl.ticks == w.ctrl.ticks &&
                p'.ctrl.live.fid == 10 && w'.ctrl.live.fid == 7 &&
                (store p').locals == (store resumed).locals &&
                (store w').locals == (store w).locals &&
                Tasks.Selection.readCell result 2 .atomic 3 == some (EchoCounter.word 0)
              do bad "joint table"
            unless (Tasks.Selection.select m result 3 {}).isNone do bad "third task"
        chosen := chosen+1
  unless late == 40 do bad "late controls"
  unless (waiting,negatives,chosen) == (12,102,48) do bad "counts"
  IO.println "Echo routes checked 12 waiter turns, 102 retries, 24 sockets and 48 fork outcomes. Verified 48 parent returns and 24 worker entries with 40 late controls. Compared 48 two-turn schedules and rejected 48 absent tasks. Rejected 12 short waiter turns and retained fallback on 126 short reads and 24 short launches."
