import HostMixedShutdownJointEarliest
import HostMixedShutdownJointPoll
import HostMixedShutdownJointPublished
import HostTaskRoundWorkerCut
import HostMixedShutdownDecode

/-! The installed Echo parent and worker run on the same registry.
    Select task one normally at site 72, including before delivery. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo joint shutdown " ++ msg))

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
  let some (p,q,_) := Signal.check bs a 57 20 worker a.budget [] | bad "handoff"
  unless Shutdown.Source.check p do bad "source"
  let m := PoolCounter.installed p a 3 57 20 worker a.budget grant
  let one : Signal.Choice := .select 1 false
  let two : Signal.Choice := .select 2 false
  let go := play p m
  let work := [two,two,two,Signal.Choice.signal 2]
  let initial := Signal.fresh q
  let start := List.replicate 8 one ++ [Signal.Choice.select 1 true] ++ List.replicate 2 one
  let first ← go initial start
  let _ ← parent first 68
  let cut ← go first [one,one]
  let v ← parent cut 72
  let waiting ← go cut [one]
  let some paused := Shutdown.Joint.suspended p 3 57 20 waiting | bad "suspended frame"
  unless waiting.main.wait == .park none && waiting.main.wake.isNone &&
      Again.atPC paused == 73 && paused.ctrl.ticks == v.ctrl.ticks+1 &&
      (store paused).locals[48]? == (store v).locals[48]? do bad "saved cursor"
  let step := Shutdown.Joint.step p 3 57 20 worker m
  unless (step waiting 17 one).isNone && (step waiting 17 .wake).isNone &&
      (step waiting 17 (.signal 2)).isNone && (step waiting 17 (.park 17)).isNone &&
      (Shutdown.Joint.step p 3 0 0 worker m cut 17 one).isNone do bad "invented progress"
  let posted ← go waiting work
  unless posted.main.wake == some Listener.Positive.codes.ok &&
      (Shutdown.Joint.step p 3 0 2 worker m posted 18 one).isNone do bad "short wake"
  let late ← go posted [one]
  let credit ← go cut work
  unless credit.main.permit && credit.main.wake.isNone do bad "credit"
  let early ← go credit [one]
  let read ← go first [one]
  let _ ← parent read 69
  let changed ← go read (work ++ [one])
  let stale ← parent changed 72
  unless (store stale).locals[46]? == some (EchoCounter.word 0) &&
      Tasks.Selection.readCell changed.pool 2 .atomic 3 == some (EchoCounter.word 1) &&
      changed.main.permit do bad "resampled counter"
  let between ← go changed [one]
  for resumed in [late,early,between] do
    let w ← parent resumed 68
    unless w.ctrl.ticks == v.ctrl.ticks+3 && !resumed.main.permit && resumed.main.wake.isNone &&
        (store w).locals[48]? == some Listener.Positive.codes.ok &&
        (store w).locals[49]? == some Listener.Positive.codes.ok &&
        (step resumed 19 .wake).isNone do bad "delivery"
    let endAt ← go resumed [one,one]
    let _ ← parent endAt 71
    unless Signal.zero p (Shutdown.Joint.clock 3 57 20 endAt) m endAt do bad "return"
  let direct ← go first (work ++ [one,one])
  unless Signal.zero p (Shutdown.Joint.clock 3 57 20 direct) m direct do bad "late load"
  let replay := Shutdown.Joint.replay p 3 57 20 worker m
  let suffix := work ++ [one,one,one]
  let turns := fun (choices : List Signal.Choice) => choices.mapIdx fun n k => (n+13,k)
  unless Tasks.Selection.readCell waiting.pool 2 .atomic 3 == some (EchoCounter.word 0) do
    bad "waiting count"
  let some (last,added) := replay waiting (turns suffix) | bad "waiting replay"
  let some (endAt,all) := replay initial (turns (start ++ [one,one,one] ++ suffix))
    | bad "handoff replay"
  unless added == 1 && all == 1 && start.length + 3 + suffix.length == 21 do
    bad "increment count or trace length"
  if files.contains "--handoff" then
    unless Shutdown.Joint.complete p 3 57 20 worker m 22 initial do bad "handoff tree"
    IO.println "Closed the handoff tree at depth 22 with a 21-turn witness."
  for done in [last,endAt] do
    let _ ← parent done 71
    let some (.done 14 value) := done.pool.tasks.read 2 | bad "worker retirement"
    unless value == Raw.Full.unit &&
        Tasks.Selection.readCell done.pool 2 .atomic 3 == some (EchoCounter.word 1) &&
        Signal.zero p (Shutdown.Joint.clock 3 57 20 done) m done do bad "replayed exit"
  let tree := Shutdown.Joint.complete p 3 57 20 worker m
  unless tree 8 waiting && !tree 7 waiting do bad "parked tree depth"
  let heads := Shutdown.Joint.before p 3 57 20 worker m
  let short := Shutdown.Joint.before p 3 0 2 worker m
  unless heads 7 waiting && heads 8 waiting && short 0 posted && !short 1 posted &&
      short 4 waiting && !short 5 waiting do bad "rolling prefix bounds"
  IO.println "The short wake budget first failed after four worker turns."
  IO.println "Closed every continuation of the parked parent at depth eight. Depth seven failed."
  let cancelled ← go {waiting with main := Cooperative.cancel Listener.Positive.codes waiting.main} [one]
  let after ← parent cancelled 68
  unless (store after).locals[49]? == some Listener.Positive.codes.cancelled &&
      cancelled.main.cancelled && cancelled.main.wake.isNone do bad "cancel"
  IO.println "Echo checked four joint exits, one cancellation and nine blocked or short selections. Both handoff and waiting replays counted one worker increment."
