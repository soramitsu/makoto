import HostTaskSegmentRelease
import HostTaskRoundWorkerCut

/-! Contrast the actual spawn outcomes. In the ordinary model the
    notification at the end of a successful worker is invalid.
    The cooperative projection consumes it and retains a permit. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Mutex.Accept.Continuous
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo interval " ++ msg))

private def input : Machine.Tape emptyObs := fun i site =>
  if i < 2 then
    let xs := (if i == 0 then "" else "1").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site


open Listener.Segments
def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := HostReserve.VC.actual (budgets root 92 75) grant input
  let b : Budget := ⟨107,4⟩
  let picks := List.replicate 8 (1,false)
  let some (p,q,r) := Listener.Configured.replay bs a 57 20 b picks | bad "listener"
  let m := Listener.Configured.activeAt p a 57 20 b
  let [refused,launched] := successors p b m r | bad "fork outcomes"
  let fresh := Rounds.freshPool q
  unless refused.tasks.next == 2 && launched.tasks.next == 3 &&
      decideEnd p b m 7 refused && !decideEnd p b m 6 refused &&
      Listener.Segments.test p b m 6 refused && !decideEnd p b m 0 refused do
    bad "closed refusal"
  unless Listener.Segments.test p b m 8 fresh && !Listener.Segments.test p b m 9 fresh &&
      !decideEnd p b m 9 fresh && !Listener.Segments.test p b m 0 launched do
    bad "unmodelled notification"
  let [_,_,_,t] := tables p b m (room b launched) launched | bad "notification prefix"
  let some (.live 14 w) := t.tasks.read 2 | bad "worker"
  let .fault .invalid := m.dispatch w | bad "ordinary driver"
  let some sent := Signal.notify p b m ⟨t,{id := 1}⟩ 2 | bad "cooperative notification"
  unless w.ctrl.ticks == 99 && sent.main.permit && !faultFree p b m t &&
      enabled p b m t && (Signal.notify p b m sent 2).isNone do bad "refinement boundary"
  IO.println "Echo closed a refusal at depth seven and refuted the ordinary task driver at depth nine with a cooperative notification."
