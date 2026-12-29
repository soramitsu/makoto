import HostWorkerSignalTrack
import HostTaskRoundWorkerCut
import HostTaskVariableResume
import HostTaskPositiveExit

/-! Read one byte on a real Echo connection with a limit of one.
    Run the positive worker and both listener paths with an actual
    task table. Use the atomic value published by that worker. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Mutex.Accept.Continuous.Duration
open Mutex.Accept.Continuous
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo signal " ++ msg))

private def input : Machine.Tape emptyObs := fun i site =>
  if i < 2 then
    let xs := (if i == 0 then "" else "1").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

private def listener (p : Schema.Program) (b : Budget) (g : Mutex.Start) (word : Raw.Full.Value) :
    IO Unit := do
  let some (.atomic 2 3 (.load k)) := Listener.Positive.load p b g | bad "reload"
  let some (true,t) := Listener.Positive.compareAt p b (k word) | bad "completion"
  let some (.ret value) := Listener.Positive.finish p b t | bad "return"
  unless value == number 0 .U8 do bad "exit status"

def main (paths : List String) : IO Unit := do
  let [path] := paths.filter (·.endsWith "echo.json") | bad "input"
  let some p := EchoLock.decode (← IO.FS.readBinFile path).data.toList | bad "decode"
  unless layout p && clearEntry p do bad "worker layout"
  let a := HostReserve.VC.actual (budgets root 92 75) grant input
  let b : Budget := ⟨107,4⟩
  let mainBudget : Budget := ⟨150,3⟩
  let .handoff q := Entry.Dispatch.start p a | bad "handoff"
  let base := enable p b (withWaiter p a 3 57 20 b 75 grant)
  let m := Signal.retiring p b base
  let some launched := schedule p b m (List.replicate 8 (1,false) ++ [(1,true)])
    (Rounds.freshPool q) | bad "launch"
  let some (.live 10 parent) := launched.tasks.read 1 | bad "parent"
  let some (some 2,h) := Listener.Configured.resume p mainBudget parent | bad "detach"
  let some poll := Listener.Positive.close p mainBudget h | bad "listener close"
  let some (.atomic 2 3 (.load k)) := Listener.Positive.load p mainBudget poll | bad "poll"
  let some ⟨.atomic,3,old⟩ := launched.cells.read 2 | bad "cell"
  let some (false,u) := Listener.Positive.compareAt p mainBudget (k old) | bad "pending"
  let ready := Listener.Positive.status (.park false)
  let some (waiting,none) := Listener.Positive.sleep p mainBudget u 0 ready | bad "park"
  let some charged := schedule p b m (List.replicate 3 (2,false)) launched | bad "worker"
  let some (.live 14 w) := charged.tasks.read 2 | bad "active"
  let some ⟨.atomic,3,word⟩ := charged.cells.read 2 | bad "updated word"
  unless w.ctrl.ticks == 99 && old == EchoCounter.word 0 &&
      word == EchoCounter.word 1 do bad "count"
  let .fault .invalid := base.dispatch w | bad "quiet driver"
  let some (c,v,signal) := Signal.send p b w waiting | bad "send"
  let some last := Signal.retire p b w c v | bad "worker returns"
  let some done := schedule p b m [(2,false)] charged | bad "retirement"
  let some (.done 14 answer) := done.tasks.read 2 | bad "result"
  unless c.ticks == 103 && last.ticks == 107 && answer == Raw.Full.unit &&
      (schedule p b m [(2,false)] done).isNone do bad "repeat"
  let some (_,after) := Listener.Positive.wake p mainBudget u signal | bad "wake"
  let some (_,_,credit) := Signal.send p b w ready | bad "early"
  let some (_,some early) := Listener.Positive.sleep p mainBudget u 0 credit | bad "permit"
  for g in [poll,after,early] do
    listener p mainBudget g word
  let code := Listener.Positive.codes
  let some (_,_,second) := Signal.send p b w (Cooperative.cancel code waiting)
    | bad "cancellation"
  let some (_,cancelled) := Listener.Positive.wake p mainBudget u second | bad "cancel wake"
  unless second.permit && (store cancelled).locals[49]? == some code.cancelled &&
      (Cooperative.cancel code signal).wake == some code.ok do bad "wake order"
  for n in [102,103,104,105,106,107] do
    let cut := {b with steps := n}
    unless (Signal.posted p cut w).isSome == decide (103 ≤ n) &&
        (Signal.finish p cut w).isSome == decide (107 ≤ n) do bad "clock cutoff"
  let stale := Mutex.movedTo w w.ctrl (EchoCounter.put (store w) 3 (number 2 .U64))
  let wrong := {ready with id := 2}
  unless (Signal.send p b w wrong).isNone && (Signal.posted p b stale).isNone &&
      (Signal.posted {p with fns := p.fns.take 38} b w).isNone &&
      (Signal.retire p b {w with aux := setSlot w.aux 1 none} c v).isNone do bad "controls"
  IO.println "Echo worker notified at 103 and retired at 107 with three listener exits, two wake races, six clocks and four refusals."
