import HostTaskPositiveExit
import HostTaskPositiveSleep
import HostTaskPositiveSignal
import HostTaskVariableInstall
import HostCellReturnFrame

/-! Park on a pending completion at the real program cursor. Test the
    immediate permit, a blocked parent, two ordered notifications and
    cancellation. Both return paths check the final break and two drops. -/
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

  let z := reference root (settings "1") 400
  let .handoff q0 := Entry.Dispatch.start p z | bad "handoff"
  let a := {z with oracle := grant}
  let rest := Clock.renew p a 57 20 worker
  let tail := Listener.Configured.install p 3 57 20 worker rest
  let m := Constructor.machine p a.budget grant tail
  let .fork _ yes := Coverage.Transcript.Startup.Offset.Alone.start m q0 9 | bad "spawn"
  let some (.live 10 w) := yes.tasks.read 1 | bad "parent"
  let some q := returned p b w 2 | bad "detach"
  let some g := Listener.Positive.close p b q | bad "close"
  let some (.atomic 2 3 (.load k)) := Listener.Positive.load p b g | bad "load"
  let some (false,u) := Listener.Positive.compareAt p b (k (EchoCounter.word 0)) | bad "cut"
  let some c := Listener.Positive.park p b u | bad "park"
  let some ⟨.atomic,3,old⟩ := yes.cells.read 2 | bad "counter cell"
  unless old == EchoCounter.word 0 && c.ticks == u.ctrl.ticks+1 do bad "pending"

  let code := Listener.Positive.codes
  let ready := Listener.Positive.status (.park false)
  let some (waiting,none) := Listener.Positive.sleep p b u 0 ready | bad "sleep"
  unless (Listener.Positive.wake p b u waiting).isNone &&
      (Listener.Positive.awake p b u code.timeout).isNone &&
      (Listener.Positive.finish p b u).isNone do bad "blocked"
  let posted := Cooperative.unpark code waiting
  let some (first,h) := Listener.Positive.wake p b u posted | bad "wake"
  let some (twice,_) := Listener.Positive.wake p b u (Cooperative.unpark code posted)
    | bad "two permits"
  unless !first.permit && twice.permit &&
      (Listener.Positive.wake p b u first).isNone do bad "consumption"
  let some (_,some early) := Listener.Positive.sleep p b u 0 (Cooperative.unpark code ready)
    | bad "posted permit"
  let some (_,cancelled) := Listener.Positive.wake p b u (Cooperative.cancel code waiting)
    | bad "cancel"
  let some (_,some immediate) := Listener.Positive.sleep p b u 0 (Cooperative.cancel code ready)
    | bad "cancel before park"
  unless (store h).locals[49]? == some code.ok &&
      (store early).locals[49]? == some code.ok &&
      (store cancelled).locals[49]? == some code.cancelled &&
      (store immediate).locals[49]? == some code.cancelled do bad "wake values"
  let some (true,t) := Listener.Positive.compareAt p b (k (EchoCounter.word 1)) | bad "direct"
  let some (.atomic 2 3 (.load k2)) := Listener.Positive.load p b h | bad "reload"
  let some (true,z) := Listener.Positive.compareAt p b (k2 (EchoCounter.word 1)) | bad "retry"
  unless z.ctrl.ticks == t.ctrl.ticks + 6 &&
      (Listener.Positive.park p {b with steps := u.ctrl.ticks} u).isNone &&
      (Listener.Positive.awake p {b with steps := h.ctrl.ticks-1} u code.ok).isNone do bad "cost"
  for done in [t,z] do
    let exactBudget : Budget := ⟨done.ctrl.ticks+4,3⟩
    let some (last,frame) := Listener.Positive.endAt p exactBudget done | bad "break"
    let some (.ret exitWord) := Listener.Positive.finish p exactBudget done | bad "return"
    unless (frame 17).isNone && (frame 12).isNone && exitWord == number 0 .U8 &&
        last.ticks == exactBudget.steps &&
        (Listener.Positive.finish p {exactBudget with steps := last.ticks-1} done).isNone do
      bad "drops"
  IO.println "Echo checked a pending park, early and repeated notification, two cancellations and both exits."
