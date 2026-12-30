import HostTypedExitDrivers
import HostMixedShutdownPassageBalanceRoutes
import HostTaskRoundWorkerCut

/-! Select actual launches and refusals on the decoded Echo listener.
    Withhold the workers' return steps until the parent can exit.
    Check the reference heap after each retirement, before exit. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept.Continuous
open Shutdown.Joint
open Coverage.Transcript.Startup
open Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo exit " ++ msg))

private def stream (cap : Nat) : Machine.Tape emptyObs := fun i site =>
  let r : Host.Reply :=
    if site.call.op == (Duration.SharedEntry.request 7).call.op then
      ⟨0,List.replicate 4096 90⟩
    else if i < 2 then
      let xs := (if i == 0 then "" else toString cap).toUTF8.data.toList
      ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    else if site.call.op == .accept then ⟨7,[]⟩
    else (Rounds.oneByte i site).val
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

private def turn (m : Mutex.Machine) (r : Mutex.Table) (i : Nat)
    (allow : Bool := false) : IO Mutex.Table := do
  let some t := Tasks.Selection.select m r i {grant := allow} | bad s!"selection {i}"
  return t

private def verify (p : Schema.Program) (m : Mutex.Machine) (r : Mutex.Table)
    (total left : Nat) (mark : Bool) : IO Unit := do
  let some (.live 10 v) := r.tasks.read 1 | bad "listener"
  unless Again.atPC v == 71 && (v.aux 38).isSome == mark do bad "terminal frame"
  let some (.exit value) := Tasks.Selection.Terminal.runOne m (.running r) (1,.normal {})
    | bad "enabled exit"
  let some f := p.fns[10]? | bad "definition"
  let some (c,s) := Listener.Positive.endAt p ⟨v.ctrl.ticks+4,3⟩ v | bad "end"
  unless value == number 0 .U8 && c.ticks == v.ctrl.ticks+4 &&
      (s 17).isNone && (s 12).isNone && (s 38).isSome == mark &&
      (Listener.Positive.finish p ⟨v.ctrl.ticks+3,3⟩ v).isNone do bad "exit control"
  for j in [12,17] do
    if (Listener.Positive.dropBoth f (setSlot v.aux j none)).isSome then bad "missing drop"
  let jobs := ExitFrames.written r v s
  let cells := ExitFrames.result r.cells jobs
  unless (ExitFrames.view emptyObs 1).count jobs 1 == left &&
      (ExitFrames.view emptyObs 2).count jobs 2 == left &&
      cells.next == r.cells.next && (cells.read 1).isSome == (left != 0) &&
      (cells.read 2).isSome == (left != 0) do bad s!"projection at {left}"
  if left != 0 then
    let projected := {r with cells := cells}
    unless Tasks.Selection.readCell projected 1 .mutex 2 == some (EchoLock.stats 0 0) &&
        Tasks.Selection.readCell projected 2 .atomic 3 == some (EchoCounter.word total) do
      bad "payload changed"
  else
    for (j,extra) in ([(1,.shared (.mutex 1)),(2,.optional (some (.shared (.atomic 2))))] :
        List (Nat × Makoto.S1.Value)) do
      let some other := Listener.Positive.dropBoth f (setSlot v.aux 38 (some extra))
        | bad "alias slot"
      let kept := ExitFrames.result r.cells (ExitFrames.written r v other)
      unless (kept.read j).isSome && (kept.read (3-j)).isNone do bad "retained alias"

private def schedules (p : Schema.Program) (m : Mutex.Machine) (total : Nat)
    (mark : Bool) (r : Mutex.Table) (left : Nat) : IO (Nat × Nat) := do
  verify p m r total left mark
  unless Tasks.Shutdown.live r == left + 1 do bad "live allowance"
  let mut states := 1
  let mut ends := 0
  for i in [2:r.tasks.next] do
    let some t := r.tasks.read i | bad "missing worker"
    match t with
    | .done .. =>
      if (Tasks.Selection.select m r i {grant := false}).isSome then bad "duplicate retirement"
    | .live _ q =>
      let .ret _ := m.dispatch q | bad "worker not ready"
      match left with
      | 0 => bad "allowance exhausted"
      | k+1 =>
        let u ← turn m r i
        let some (.done 14 _) := u.tasks.read i | bad "worker retirement"
        let (visited,leaves) ← schedules p m total mark u k
        states := states + visited
        ends := ends + leaves
  if left == 0 then return (1,1)
  if ends == 0 then bad "no worker step"
  return (states,ends)

private def trial (p : Schema.Program) (plan : List Bool) : IO (Nat × Nat) := do
  let b : Budget := ⟨28,3⟩
  let input := {root with budget := ⟨400,3⟩,fuel := 512,next := 0}
  let req := HostReserve.VC.actual input grant (Observation.tape emptyObs (stream plan.length))
  let .handoff v := Entry.Dispatch.start p req | bad "entry"
  let m := Publication.model p req (Both.fromPolicy (fun _ => grant) input) 3 0 19 b
  let d := Interrupt.driver p 3 0 19 b m
  let .one (.running ready) := start d v 8 | bad "startup"
  let mut r := ready
  for allow in plan do
    r ← turn d r 1 allow
    r ← turn d r 1
    if !allow then
      r ← turn d r 1
      r ← turn d r 1
    r ← turn d r 1
  let workers := plan.count true
  unless r.tasks.next == workers + 2 do bad "worker count"
  for i in [2:r.tasks.next] do
    r ← turn d r i
    r ← turn d r i
    let some (.live 14 after) := r.tasks.read i | bad "worker"
    let .ret _ := d.dispatch after | bad "return"
  r ← turn d r 1
  r ← turn d r 1
  let mark := plan.contains false
  schedules p d plan.length mark r workers

def main (args : List String) : IO Unit := do
  let root::_ := args | bad "provide Windows Core directory"
  let file := System.FilePath.mk root / "echo.json"
  let some p := EchoLock.decode (← IO.FS.readBinFile file).data.toList | bad "decode"
  unless Publication.checked p ⟨28,3⟩ 19 do bad "source"
  let mut states := 0
  let mut leaves := 0
  for plan in [[false],[true],[false,false],[true,false],[false,true],
      [true,true],[true,false,true],[true,true,true]] do
    let (visited,ends) ← trial p plan
    states := states+visited
    leaves := leaves+ends
  unless states == 34 && leaves == 15 do bad s!"schedule coverage {states} {leaves}"
  IO.println "Checked 34 enabled Echo exits and 15 full retirement orders, both listener frames, duplicate returns and aliases."
