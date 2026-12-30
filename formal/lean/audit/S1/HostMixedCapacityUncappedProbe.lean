import HostMixedCapacityUncapped

/-! Check that the first uncapped receive reaches exactly the
    same read as its setup-free suffix. -/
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
  let mut cases := 0
  for (port,limit) in [("",""),("","0"),("1717","0"),("65536","-1")] do
    for retry in [0,1] do
      let rs := settings port limit retry
      let a := HostReserve.VC.actual (budgets root 400 400) grant rs
      let .handoff q := Entry.Dispatch.start p a | bad "handoff"
      let rest := Clock.renew p a 57 48 worker
      let m := Response.control p 3 57 48 worker a.budget grant rest
      let .one (.running before) := Coverage.Transcript.Startup.Offset.Alone.start m q 6
        | bad "allocation"
      let some (.live 10 first) := before.tasks.read 1 | bad "parent"
      let b : Budget := ⟨first.ctrl.ticks+48,3⟩
      let some top := Listener.Positive.steps b p f sites first | bad "setup"
      let some path := Listener.Configured.discover p b f 48 first | bad "full path"
      let some tail := Listener.Configured.discover p b f 41 top | bad "tail path"
      let some (flag,v,x) := Listener.Configured.receive p b first | bad "full read"
      let some (again,w,y) := Listener.Configured.receive p b top | bad "tail read"
      unless path == sites ++ tail && top.ctrl.ticks == first.ctrl.ticks+6 &&
          (Listener.Configured.discover p b f (tail.length-1) top).isNone &&
          (Listener.Configured.discover p b f (path.length-1) first).isNone &&
          flag == again && flag == (retry == 1) && x == y &&
          v.ctrl.ticks == w.ctrl.ticks && (store v).locals == (store w).locals &&
          v.data.host.world.history == w.data.host.world.history &&
          v.data.host.world.history.length == first.data.host.world.history.length+1
        do bad "prefix transfer"
      cases := cases+1
  unless cases == 8 do bad "coverage"
  IO.println "Echo uncapped setup verified eight prefix transfers and rejected 16 short scans."
