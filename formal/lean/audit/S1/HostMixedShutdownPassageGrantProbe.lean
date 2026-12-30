import HostMixedShutdownPassageGrantSource
import HostTaskRoundWorkerCut

/-! A suspended listener answers the per-task check even if
    no task can move. Remove the last worker without notifying to
    distinguish the invalid schedule from a real delivery. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo listener progress " ++ msg))

private def input : Machine.Tape emptyObs := fun i site =>
  if i < 2 then
    let xs := (if i == 0 then "" else "1").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

private def parent (j : Signal.Joint) (site : Nat) : IO Mutex.Start := do
  let some (.live 10 v) := j.pool.tasks.read 1 | bad "parent"
  unless Again.atPC v == site do bad s!"expected {site}, found {Again.atPC v}"
  return v

private def worker : Budget := ⟨107,4⟩

private def play (p : Schema.Program) (m : Mutex.Machine) (j : Signal.Joint)
    (ks : List Signal.Choice) : IO Signal.Joint := do
  let mut s := j
  for k in ks do
    let some t := Shutdown.Joint.step p 3 57 20 worker m s 13 k | bad "stopped"
    s := t
  return s

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := HostReserve.VC.actual (budgets root 92 75) grant input
  let some p := EchoLock.decode bs | bad "decode"
  let .handoff q := Entry.Dispatch.start p a | bad "handoff"
  unless Shutdown.Joint.Publication.checked p worker 20 do bad "source"
  let m := PoolCounter.installed p a 3 57 20 worker a.budget grant
  let one : Signal.Choice := .select 1 false
  let two : Signal.Choice := .select 2 false
  let go := play p m
  let work := [two,two,two,Signal.Choice.signal 2]
  let start := List.replicate 8 one ++ [Signal.Choice.select 1 true] ++ List.replicate 2 one
  let first ← go (Signal.fresh q) start
  let _ ← parent first 68
  let snapshot ← go first [one]
  let _ ← parent snapshot 69
  let waiting ← go snapshot [one,one]
  let _ ← parent waiting 72
  let posted ← go waiting work
  let early ← go snapshot work
  let test := Shutdown.Joint.before p 3 57 20 worker m 1
  unless waiting.main.wait == .park none && posted.main.wake.isSome && early.main.permit &&
      test waiting && test posted && test early do bad "delivery"
  let orphan := {waiting with pool := Signal.done waiting.pool 2}
  let d := Shutdown.Joint.clock 3 57 20 orphan
  unless Signal.Tree.allLive p worker d m orphan && !test orphan do bad "missing worker"
  let lost := {posted with main := {posted.main with wait := .park none, wake := none}}
  unless Signal.Tree.allLive p worker d m lost && !test lost do bad "missing wake"
  IO.println "Echo accepted live, queued and early wakes and rejected two orphaned parks."
