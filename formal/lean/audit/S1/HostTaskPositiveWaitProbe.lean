import HostTaskPositiveCompare
import HostTaskVariableInstall
import HostCellReturnFrame

/-! Reuse the granted task's actual option and Result frames to reach
    a loop header for a positive limit. Exercise close, then both outcomes
    of the comparison with the word read from the scheduled registry. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo shutdown " ++ msg))

private def settings (limit : String) : Machine.Tape emptyObs := fun n site =>
  let xs := (if n == 0 then "" else limit).toUTF8.data.toList
  let r : Host.Reply := if n < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩
    else if site.call.op == .netClose then ⟨-1,[]⟩ else ⟨1,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

private def returned (p : Schema.Program) (b : Budget) (w : Mutex.Start)
    (id : Nat) : Option Mutex.Start := do
  let j := some id
  let stop ← Mutex.Accept.Post.walk p b j (Mutex.Accept.Post.before j) w.ctrl
  let mid ← Mutex.Accept.Post.firstFrame (Mutex.Accept.Post.working w j)
  let endAt ← Mutex.Accept.Post.walk p b j (Mutex.Accept.Post.later j) stop
  let (seen,out) ← Mutex.Accept.Post.secondFrame mid
  guard (seen == j && out.grants.workers.isEmpty && Mutex.Accept.Post.finished j endAt)
  return ⟨endAt,w.data,out.slots⟩

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let b : Budget := ⟨600,3⟩
  let worker : Budget := ⟨106,4⟩
  for cap in [1,2] do
    let rs := settings (toString cap)
    let z := reference root rs 400
    let .handoff q0 := Entry.Dispatch.start p z | bad "handoff"
    let a := {z with oracle := grant}
    let rest := Clock.renew p a 57 20 worker
    let tail := Listener.Configured.install p 3 57 20 worker rest
    let m := Constructor.machine p a.budget grant tail
    let .fork _ yes := Coverage.Transcript.Startup.Offset.Alone.start m q0 9 | bad "spawn"
    let some (.live 10 w) := yes.tasks.read 1 | bad "parent"
    let some first := returned p b w 2 | bad "detach"
    let mut q := first
    if cap == 2 then
      unless (Listener.Positive.close p b first).isNone do bad "early close"
      let some (false,c,_) := Listener.Configured.receive p b first | bad "second accept"
      let some (v,_) := Listener.Configured.send p b worker c | bad "second send"
      let some second := returned p b (Mutex.Accept.back v (some 3)) 3 | bad "second detach"
      q := second
    let some g := Listener.Positive.close p b q | bad "close"
    unless g.ctrl.ticks == q.ctrl.ticks+11 && place machine g.ctrl.live.stack == 68 &&
        (store g).locals[22]? == some (number cap .U64) &&
        (store g).locals[44]? == some (number (-1) .I64) &&
        g.data.host.world.history.length == q.data.host.world.history.length+1 do bad "close result"
    unless (Listener.Positive.close p {b with steps := g.ctrl.ticks - 1} q).isNone &&
        (Listener.Positive.load p {b with steps := g.ctrl.ticks} g).isNone do bad "budget"
    let some (.atomic 2 3 (.load k)) := Listener.Positive.load p b g | bad "load"
    for x in [cap-1,cap,cap+1] do
      let node := k (EchoCounter.word x)
      let some (done,u) := Listener.Positive.compareAt p b node | bad s!"compare {x}/{cap}"
      unless u.ctrl.ticks == g.ctrl.ticks+3 && done == decide (x ≥ cap) &&
          place machine u.ctrl.live.stack == (if done then 71 else 72) do bad "cut"
  IO.println "Echo closed after 1 and 2 accepts and checked 6 poll outcomes and 4 budget cuts."
