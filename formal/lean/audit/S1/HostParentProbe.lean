import HostParentCheck
import HostParentReached
import HostParentRelease
import HostMixedShutdownPassageGrantSource
import HostTaskRoundWorkerCut

/-! Inspect the parent at handoff, across a park and around
    early and queued notifications in the released Echo source. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo parent inventory " ++ msg))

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

private def audit (p : Schema.Program) (v : Mutex.Start) : IO Unit := do
  let x := v.data.host.calls
  let y := x.live
  let s := y.store
  let changed := fun (z : Calls.State) => {v with data :=
    {v.data with host := {v.data.host with calls := z}}}
  let localEdit := fun t => changed {x with live := {y with store := t}}
  let put := fun i val => localEdit {s with locals := s.locals.set i val}
  let edits := [
    changed {x with live := {y with fid := 11}},
    changed {x with saved := [y]},
    changed {x with live := {y with views := [5]}},
    localEdit {s with tickets := [⟨3,[],4,1,0⟩]},
    put 3 (number 2 .U64),put 5 (number 2 .I64),
    put 12 (.node (.box 7) [Raw.Full.unit]),put 17 Raw.Full.unit,
    {v with aux := fun i => if i = 12 then none else v.aux i},
    {v with aux := fun i => if i = 17 then some (.shared (.atomic 3)) else v.aux i},
    put 21 (number 0 .U64),put 22 (number 2 .U64)]
  let good := fun a => Parent.checked p a 1 1 1
  unless good v && s.retired.isEmpty do bad "original"
  if edits.any good || Parent.checked p v 2 1 1 || Parent.checked p v 1 2 1 ||
      Parent.checked p v 1 1 2 then bad "edited"
  let later := localEdit {s with retired := [17]}
  unless good later && Calls.engine.books later.data.host.calls == [17] do bad "retirement"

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
  let x := q.data.host.calls
  unless q.data.next == a.next && Calls.shape p x && (Calls.engine.books x).isEmpty do
    bad "initial"
  for j in [first,snapshot,waiting,posted,early] do
    let some (.live 10 v) := j.pool.tasks.read 1 | bad "missing"
    audit p v
  IO.println "Echo handoff and five parent states passed, preserving retired identities and refusing fifteen edits per state."
