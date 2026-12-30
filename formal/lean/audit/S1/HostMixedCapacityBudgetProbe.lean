import HostMixedCapacityBudget

/-! Vary both dispatch budgets around the actual endpoint.
    Check discovery fuel independently of statement ticks. -/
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
  let some f := p.fns[10]? | bad "parent"
  let worker : Budget := ⟨106,4⟩
  let mut reads := 0
  let mut forks := 0
  let mut costs : List Nat := []
  for (port,limit,wait) in [("","",false),("8","",false),("","2",true),("7171","2",true)] do
    for retry in [0,3] do
      let rs := settings port limit retry
      let a := HostReserve.VC.actual (budgets root 400 400) grant rs
      let .handoff q := Entry.Dispatch.start p a | bad "handoff"
      let rest := Clock.renew p a 57 48 worker
      let m := Response.control p 3 57 48 worker a.budget grant rest
      let .one (.running before) :=
        Coverage.Transcript.Startup.Offset.Alone.start m q (if wait then 7 else 6)
        | bad "allocation"
      let some (.live 10 first) := before.tasks.read 1 | bad "parent"
      let mut v := first
      for i in [:retry+1] do
        let full := Listener.Configured.Discovery.full 3 v
        let some (flag,w,x) := Listener.Configured.receive p full v | bad "read"
        let some path := Listener.Configured.discover p full f 48 v | bad "discover"
        unless flag == (i < retry) && path.length ≤ 48 &&
            (Listener.Configured.discover p full f (path.length-1) v).isNone &&
            Listener.Configured.discover p full f path.length v == some path do bad "fuel cutoff"
        let n := v.ctrl.ticks
        let cost := w.ctrl.ticks-n
        unless cost > 0 && cost ≤ path.length do bad "ticks"
        if !costs.contains cost then costs := cost :: costs
        for ticks in [0,w.ctrl.ticks-1,w.ctrl.ticks,w.ctrl.ticks+1,n+48,n+500] do
          let b : Budget := ⟨ticks,3⟩
          let actual := Listener.Configured.receive p b v
          if ticks < w.ctrl.ticks then
            unless actual.isNone do bad "alternate early read"
          else
            let some (again,u,y) := actual | bad "missed read"
            unless Listener.Configured.discover p b f 48 v == some path &&
                flag == again && x == y && w.ctrl.ticks == u.ctrl.ticks &&
                (store w).locals == (store u).locals && u.data.next == w.data.next &&
                w.data.host.world.history == u.data.host.world.history do bad "changed read"
        reads := reads+1
        v := w
      for ticks in [0,v.ctrl.ticks+4,v.ctrl.ticks+5,v.ctrl.ticks+500] do
        let got := Listener.Configured.send p ⟨ticks,3⟩ worker v
        if ticks < v.ctrl.ticks+5 then
          unless got.isNone do bad "early launch"
        else
          let some (parent,child) := got | bad "expected launch"
          unless parent.ctrl.ticks == v.ctrl.ticks+5 && child.ctrl.ticks == 0 &&
              (store child).locals[0]? == some (number 7 .I64) do bad "launch state"
      forks := forks+1
  unless (reads,forks) == (20,8) && costs.mergeSort == [10,11,13,14,16,19] do
    bad s!"coverage {reads} {forks} {costs}"
  IO.println "Echo exact clock checked 120 read budgets, 40 discovery fuel boundaries and 32 launch budgets. Observed costs 10, 11, 13, 14, 16 and 19."
