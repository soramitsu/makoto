import HostWorkerJointEarliest
import HostWorkerCoopRelease
import HostTaskRoundWorkerCut

/-! Both clocks are short at the real park site. Check the exact
    proposed worker reservation, rejection of a broken listener and
    the closed tree. The optional whole run starts before both spawn
    choices and any shared cell construction. -/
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


def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := HostReserve.VC.actual (budgets root 92 75) grant input
  let b : Budget := ⟨106,4⟩
  let d : Budget := ⟨128,3⟩
  let high : Budget := ⟨150,3⟩
  let parent : Signal.Choice := .select 1 false
  let child : Signal.Choice := .select 2 false
  let actions := List.replicate 8 parent ++ [.select 1 true] ++ List.replicate 4 parent
  let some (p,_,s) := Signal.check bs a 57 20 b d actions | bad "listener"
  let m := Listener.Configured.activeAt p a 57 20 b
  let some ready := Signal.play p b d m s [child,child,child] | bad "worker"
  let altered := {ready with main := {ready.main with id := 0}}
  unless Signal.Tree.Reserve.price p b d high m ready 1 == some 107 &&
      Signal.Tree.Reserve.price p b d high m ready 2 == some 108 &&
      (Signal.Tree.Reserve.price p b d d m ready 1).isNone &&
      (Signal.Tree.Reserve.price p b d high m altered 2).isNone do bad "clock diagnosis"
  let before := Signal.Tree.Finite.before p b high m
  unless before 3 s && !before 4 s && !Signal.Tree.Finite.before p b d m 1 s do
    bad "earliest blocked prefix"
  let whole := paths.contains "--whole"
  let (prefixSteps,depth) := if whole then ([],24) else (actions,9)
  let qualify := Signal.Tree.Reserve.qualify bs a 57 20
  let some (_,_,big,updated,_) := qualify b d prefixSteps depth 107 150 | bad "schedule search"
  unless big.steps == 107 && big.depth == b.depth && updated.steps == 150 &&
      updated.depth == d.depth && (qualify b d actions 9 105 150).isNone do bad "ceilings"
  let credited := actions ++ [child,child,child,.signal 2]
  let some (_,_,same,clock,_) := qualify big updated credited 4 140 180 | bad "ordinary"
  unless same.steps == 107 && clock.steps == 150 && same.depth == big.depth &&
      clock.depth == updated.depth do bad "unnecessary retry"
  if whole then IO.println "Echo checked both spawn outcomes and every joint continuation from the decoded handoff."
  IO.println "Echo raised the worker clock from 106 to 107 and the listener clock from 128 to 150, retained both on a closed prefix and refused three invalid requests."
