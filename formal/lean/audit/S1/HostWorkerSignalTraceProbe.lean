import HostWorkerJointMaximal
import HostWorkerSignalEntry
import HostTaskRoundWorkerCut

/-! Interleave the actual accepting listener with its selected
    worker. Check the permit on both sides of the park and force
    every poll to read the shared registry in the resulting table. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Mutex.Accept.Continuous
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo joint " ++ msg))

private def input : Machine.Tape emptyObs := fun i site =>
  if i < 2 then
    let xs := (if i == 0 then "" else "1").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site


private def ready (p : Schema.Program) (budget : Budget) (base : Mutex.Machine)
    (t : Signal.Joint) : IO Unit := do
  let some (.done 14 value) := t.pool.tasks.read 2 | bad "worker return"
  unless value == Raw.Full.unit && t.main.wake.isNone &&
      Signal.zero p budget base t &&
      Tasks.Selection.readCell t.pool 2 .atomic 3 == some (EchoCounter.word 1)
    do bad "return"

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := HostReserve.VC.actual (budgets root 92 75) grant input
  let b : Budget := ⟨107,4⟩
  let budget : Budget := ⟨150,3⟩
  let parent : Signal.Choice := .select 1 false
  let child : Signal.Choice := .select 2 false
  let actions := List.replicate 8 parent ++ [.select 1 true] ++ List.replicate 4 parent
  let some (p,_,s) := Signal.check bs a 57 20 b budget actions | bad "listener"
  let base := Listener.Configured.activeAt p a 57 20 b
  let play := Signal.play p b budget base
  let work := [child,child,child,.signal 2]
  let some (.live 10 u) := s.pool.tasks.read 1 | bad "caller"
  unless place machine u.ctrl.live.stack == 72 && u.ctrl.ticks == 128 do bad "park site"
  let some waiting := play s [.park 5] | bad "suspend"
  let history := actions ++ [.park 5]
  let bound := Signal.Tree.Finite.allowance b waiting history
  unless bound == 108 && waiting.main.result.isNone &&
      Signal.Tree.Finite.before p b budget base bound waiting do bad "bounded listener retry"
  unless Signal.Tree.Finite.untilParent p b budget base bound waiting do bad "maximal wait"
  let short : Budget := ⟨130,3⟩
  let some (r,_,parked) := Signal.check bs a 57 20 b short history | bad "short launch"
  let test := Listener.Configured.activeAt r a 57 20 b
  let some posted := Signal.play r b short test parked work | bad "short notification"
  unless parked.main.wait == .park none && parked.main.result.isNone &&
      posted.main.wake == some Listener.Positive.codes.ok &&
      (Signal.Tree.moves r b short test posted).isEmpty do bad "short stall"
  let check := Signal.Tree.Finite.untilParent r b short test
  unless check 4 parked && !(check 5 parked) &&
      !(check (Signal.Tree.Finite.allowance b parked history) parked) do bad "stalled retry"
  unless waiting.main.wait == .park none && (play waiting [parent]).isNone &&
      (play waiting [.wake]).isNone && (play waiting [.park 6]).isNone &&
      (play waiting [.signal 1]).isNone && (play waiting [.signal 2]).isNone &&
      !Signal.zero p budget base waiting do bad "blocked"
  let some awake := play waiting work | bad "late unpark"
  unless awake.main.wake == some Listener.Positive.codes.ok &&
      (play awake [parent]).isNone && (play awake [.signal 2]).isNone &&
      (play awake [.wake,.wake]).isNone do bad "receipt"
  let some delayed := play awake [.wake,parent,parent] | bad "resume"
  ready p budget base delayed
  let some credit := play s work | bad "early unpark"
  unless credit.main.permit && credit.main.wake.isNone do bad "permit"
  let some early := play credit [.park 100,parent,parent] | bad "immediate"
  unless !early.main.permit do bad "permit consumed"
  ready p budget base early
  let some (v,_,again) := Signal.check bs a 57 20 b budget
    (actions ++ [.park 0,child,child,child,.signal 2,.wake,parent,parent]) | bad "full trace"
  ready v budget (Listener.Configured.activeAt v a 57 20 b) again
  IO.println "Echo joint replay checked early and late unpark, a full trace from Core, eight rejected selections and a blocked retry at 130 ticks."
