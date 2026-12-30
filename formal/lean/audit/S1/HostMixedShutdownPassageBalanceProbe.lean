import HostMixedShutdownPassageBalanceCoverage
import HostMixedShutdownPassageBalanceThree
import HostTaskRoundWorkerCut

/-! A refusal between two granted accepts charges the same
    counter exactly once. One worker signals during comparison,
    the other after the listener has parked. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
open Shutdown.Joint
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo balance " ++ msg))

private def replies : Machine.Tape emptyObs := fun i site =>
  if site.call.op == (Duration.SharedEntry.request 7).call.op then
    let r : Host.Reply := ⟨0,List.replicate 4096 90⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if i < 2 then
    let xs := (if i == 0 then "" else "3").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else if site.call.op == .accept then
    let r : Host.Reply := ⟨7,[]⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

private def worker : Budget := ⟨28,3⟩

private def advance (p : Schema.Program) (m : Mutex.Machine) (j : Signal.Joint)
    (ks : List Signal.Choice) (pc : Nat) (count : Int) : IO Signal.Joint := do
  let mut s := j
  for k in ks do
    let some t := Shutdown.Joint.step p 3 0 19 worker m s 13 k | bad s!"no turn toward {pc}"
    s := t
  let some (.live 10 v) := s.pool.tasks.read 1 | bad "listener"
  unless Again.atPC v == pc do bad s!"expected PC {pc}, found {Again.atPC v}"
  unless Tasks.Selection.readCell s.pool 2 .atomic 3 == some (EchoCounter.word count) do
    bad s!"expected counter {count} at PC {pc}"
  return s

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Duration.SharedEntry.inspect bs | bad "decode"
  unless Duration.SharedEntry.statusTypes p && Publication.checked p worker 19 do bad "source"
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 23}
  let req := HostReserve.VC.actual input grant replies
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let some setup := Publication.readSetup p req v | bad "setup"
  unless setup.cap == 3 do bad "cap"
  let m := Publication.model p req req 3 0 19 worker
  let one : Signal.Choice := .select 1 false
  let yes : Signal.Choice := .select 1 true
  let work := fun i => [Signal.Choice.select i false,.select i false,.signal i]
  let go := advance p m
  let first ← go (Signal.fresh v) (List.replicate 8 one) 50 0
  let second ← go first [yes,one,one] 50 0
  let charge ← go second [one,one] 61 0
  let third ← go charge [one,one,one] 50 1
  let poll ← go third [yes,one,one] 68 1
  unless poll.pool.tasks.next == 4 do bad "allocation"
  let loaded ← go poll [one] 69 1
  let early ← go loaded (work 3) 69 2
  unless early.main.permit do bad "missing permit"
  let resumed ← go early [one,one] 68 2
  let waiting ← go resumed [one,one,one] 72 2
  unless waiting.main.wait == .park none && !waiting.main.permit do bad "park"
  let posted ← go waiting (work 2) 72 3
  unless posted.main.wake.isSome do bad "wake"
  let done ← go posted [one,one,one] 71 3
  unless Signal.zero p (Shutdown.Joint.clock 3 0 19 done) m done do bad "exit"
  for i in [2,3] do
    let some (.done 14 _) := done.pool.tasks.read i | bad "retirement"
    if (Signal.notify p worker m done i).isSome then bad "duplicate"
  IO.println "Echo counted two workers and one refused fork, with one permit and one delivered wake."
