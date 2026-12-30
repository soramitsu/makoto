import HostWorkerJointSource
import HostTaskRoundWorkerCut

/-! Check every cooperative continuation at the park site, including
    early notification. The larger optional run starts at the
    initial entry, before the first shared cell or spawn. -/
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
  let b : Budget := ⟨107,4⟩
  let budget : Budget := ⟨150,3⟩
  let parent : Signal.Choice := .select 1 false
  let child : Signal.Choice := .select 2 false
  let actions := List.replicate 8 parent ++ [.select 1 true] ++ List.replicate 4 parent
  let some (p,_,s) := Signal.check bs a 57 20 b budget actions | bad "listener"
  let base := Listener.Configured.activeAt p a 57 20 b
  let play := Signal.play p b budget base
  let run := Signal.Tree.finish p b budget base
  let some waiting := play s [.park 0] | bad "park"
  let some credit := play s [child,child,child,.signal 2] | bad "signal"
  unless run 9 s && run 8 waiting && run 4 credit && !run 3 credit do
    bad "schedule closure"
  let broken := {waiting with pool := waiting.pool.replaceCell 1 none}
  let missing := {waiting with pool := {waiting.pool with tasks := waiting.pool.tasks.put 2 none}}
  let late := Listener.Configured.activeAt p a 57 20 ⟨106,4⟩
  unless !run 9 missing && !run 9 broken &&
      !(Signal.Tree.finish p ⟨106,4⟩ budget late 9 s) &&
      !(Signal.Tree.finish p b ⟨128,3⟩ base 9 s) do bad "fault checks"
  if paths.contains "--whole" then
    let some (p₀,_,s₀) := Signal.check bs a 57 20 b budget [] | bad "entry"
    let m := Listener.Configured.activeAt p₀ a 57 20 b
    unless Signal.Tree.finish p₀ b budget m 24 s₀ do bad "whole tree"
    IO.println "Echo checked both spawn outcomes and every cooperative continuation from the decoded handoff."
  IO.println "Echo closed all park schedules in nine levels, plus a blocked prefix and an early permit, and rejected five changed cases."
