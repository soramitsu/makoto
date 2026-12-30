import HostWorkerSignalBound
import HostTaskRoundWorkerCut

/-! Interleave two real workers while the main task is parked.
    Both signal orders must preserve the pending permit and the
    completed task slots. A third post from either slot is refused. -/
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
    let xs := (if i == 0 then "" else "2").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if site.call.op == .accept then Rounds.oneByte 3 site
  else if i == 5 && site.call.op == .recv then Rounds.oneByte 4 site
  else Rounds.oneByte i site


private def finished (r : Mutex.Table) (i : Nat) : Bool :=
  match r.tasks.read i with
  | some (.done 14 x) => x == Raw.Full.unit
  | _ => false

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := HostReserve.VC.actual (budgets root 92 75) grant input
  let b : Budget := ⟨107,4⟩
  let budget : Budget := ⟨210,3⟩
  let parent : Signal.Choice := .select 1 false
  let round := [parent,.select 1 true,parent]
  let actions := List.replicate 7 parent ++ round ++ round ++ [parent,parent,parent,.park 0]
  let some (p,_,s) := Signal.check bs a 57 20 b budget actions | bad "initial park"
  let base := Listener.Configured.activeAt p a 57 20 b
  let play := Signal.play p b budget base
  let left : Signal.Choice := .select 2 false
  let right : Signal.Choice := .select 3 false
  let quiet := [left,right,left,right,left,right]
  let some locked := play s quiet | bad "siblings"
  let some (.live 10 before) := s.pool.tasks.read 1 | bad "initial task"
  let some (.live 10 after) := locked.pool.tasks.read 1 | bad "held task"
  unless locked.main.wait == .park none && locked.main.wake.isNone &&
      before.ctrl.ticks == after.ctrl.ticks && place machine after.ctrl.live.stack == 72 &&
      locked.pool.tasks.next == 4 && (play locked [parent]).isNone &&
      Tasks.Selection.readCell locked.pool 2 .atomic 3 == some (EchoCounter.word 2) &&
      quiet.all Signal.quiet && (quiet.map Signal.slot).count 1 == 0 do bad "blocked listener"
  for i in [2,3] do
    let some (.live 14 w) := locked.pool.tasks.read i | bad "worker slot"
    unless w.ctrl.ticks == 99 && (quiet.map Signal.slot).count i == 3 do bad "worker account"
  for (i,j) in [(2,3),(3,2)] do
    let turns := quiet ++ [.signal i,.signal j]
    let some t := play locked [.signal i,.signal j] | bad "posted workers"
    unless t.main.permit && t.main.wake == some Listener.Positive.codes.ok &&
        finished t.pool i && finished t.pool j && (play t [.signal i]).isNone &&
        (turns.map Signal.slot).count i == 4 && (turns.map Signal.slot).count j == 4 &&
        turns.length ≤ (s.pool.tasks.next-2)*b.steps do bad "post accounting"
    let some out := play t [.wake,parent,parent] | bad "resume"
    unless out.main.permit && out.main.wake.isNone && Signal.zero p budget base out do
      bad "lost permit"
  IO.println "Echo kept the listener parked through six sibling turns and checked both eight-turn signal orders, two retained permits and three refusals."
