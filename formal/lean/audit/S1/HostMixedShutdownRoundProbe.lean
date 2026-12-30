import HostMixedShutdownRound
import HostMixedShutdownDecode

/-! Select the real parent through one or two admissions and the poll.
    Check that plain dispatch falls through at PC 72, then
    supply a notification or cancellation explicitly when exercising
    wakeup. Neither event changes the scheduled atomic word. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Reader.Limit.Decision
open FirstWrap.Counter.Capacity
open Listener.Positive (codes status)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo shutdown round " ++ msg))

private def tape (limit : Nat) (answer : Int) : Machine.Tape emptyObs := fun n site =>
  let xs := (if n == 0 then "" else toString limit).toUTF8.data.toList
  let r : Host.Reply := if n < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩
    else if n == 2 then ⟨1,[]⟩
    else if site.call.op == .netClose then ⟨answer,[]⟩
    else ⟨7,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

private def parent (t : Mutex.Table) (site : Nat) : IO Mutex.Start := do
  let some (.live 10 v) := t.tasks.read 1 | bad "parent"
  unless Again.atPC v == site do bad s!"expected {site}, found {Again.atPC v}"
  return v

private def pick (m : Mutex.Machine) (t : Mutex.Table) (choice : Bool := false) :
    IO Mutex.Table := do
  let some r := Tasks.Selection.select m t 1 {grant := choice} | bad "selection"
  return r

private def poll (p : Schema.Program) (m : Mutex.Machine) (t : Mutex.Table) (x total : Nat) :
    IO (Mutex.Table × Mutex.Start) := do
  let v ← parent t 68
  let word := EchoCounter.word x
  unless Tasks.Selection.readCell t 2 .atomic 3 == some word &&
      (Listener.Positive.load p ⟨v.ctrl.ticks,3⟩ v).isNone do bad "load control"
  let s ← pick m t
  let a ← parent s 69
  unless (store a).locals[46]? == some word && a.ctrl.ticks == v.ctrl.ticks+1 &&
      (Listener.Positive.compareAt p ⟨a.ctrl.ticks+1,3⟩ a).isNone do bad "compare control"
  let done := decide (x ≥ total)
  let r ← pick m s
  let w ← parent r (if done then 71 else 72)
  unless Tasks.Selection.readCell r 2 .atomic 3 == some word &&
      (store w).locals[47]? == some (bit done) && w.ctrl.ticks == v.ctrl.ticks+3 do
    bad "choice"
  return (r,w)

private def trial (p : Schema.Program) (plan : List Bool) (answer : Int) : IO Bool := do
  let worker : Budget := ⟨1,2⟩
  let a := HostReserve.VC.actual (budgets root 400 400) grant (tape plan.length answer)
  let .handoff q := Entry.Dispatch.start p a | bad "handoff"
  let rest := Clock.renew p a 0 19 worker
  let m := Coverage.Transcript.Startup.Offset.Alone.FirstPair.machineAt p 3 0 19 worker rest a.budget grant
  let .one (.running ready) :=
    Coverage.Transcript.Startup.Offset.Alone.start m q 8 | bad "allocation"
  let mut t := ready
  for allow in plan do
    let _ ← parent t 50
    t ← pick m t allow
    t ← pick m t
    if !allow then
      t ← pick m t
      t ← pick m t
    let _ ← parent t 32
    t ← pick m t
  let v ← parent t 68
  let x := plan.count false
  unless (store v).locals[44]? == some (number answer .I64) &&
      (v.aux 38).isSome == decide (0 < x) do bad "status or auxiliary"
  let (r,w) ← poll p m t x plan.length
  if x == plan.length then
    let some (.exit value) := Tasks.Selection.Terminal.runOne m (.running r) (1,.normal {})
      | bad "exit"
    let some (c,frame) := Listener.Positive.endAt p ⟨w.ctrl.ticks+4,3⟩ w | bad "end"
    unless value == number 0 .U8 && c.ticks == w.ctrl.ticks+4 &&
        (frame 17).isNone && (frame 12).isNone &&
        (Listener.Positive.finish p ⟨w.ctrl.ticks+3,3⟩ w).isNone do bad "exit control"
    return true
  let b : Budget := ⟨w.ctrl.ticks+3,3⟩
  -- The plain task model has no park action. Check both budgets
  -- separately from the cooperative wait and wake transitions below.
  let .fault .limit := m.dispatch w | bad "expected plain PC 72 fallback"
  let .fault .limit := rest.dispatch w | bad "expected base PC 72 fallback"
  let large := Clock.renew p a 0 2000 ⟨107,4⟩
  let plain := Coverage.Transcript.Startup.Offset.Alone.FirstPair.machineAt p 3 0 2000
    ⟨107,4⟩ large a.budget grant
  let .fault .limit := plain.dispatch w | bad "expected plain large-budget PC 72 fallback"
  let some (waiting,none) := Listener.Positive.sleep p b w 0 (status (.park false))
    | bad "wait"
  unless (Listener.Positive.wake p b w waiting).isNone &&
      (Listener.Positive.finish p b w).isNone &&
      (Listener.Positive.park p ⟨w.ctrl.ticks,3⟩ w).isNone &&
      (Listener.Positive.awake p b w codes.timeout).isNone do bad "pending control"
  for (signal,value) in [(Cooperative.unpark codes waiting,codes.ok),
      (Cooperative.cancel codes waiting,codes.cancelled)] do
    let some (_,u) := Listener.Positive.wake p b w signal | bad "wake"
    unless u.ctrl.ticks == b.steps && (store u).locals[48]? == some value &&
        (store u).locals[49]? == some value && (u.aux 38).isSome == (w.aux 38).isSome &&
        (Listener.Positive.awake p ⟨w.ctrl.ticks+2,3⟩ w value).isNone do bad "retry control"
    let _ ← poll p m (r.resume 1 10 u) x plan.length
  return false

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Polling.Shutdown.Source.check p do bad "source"
  let mut exits := 0
  let mut parks := 0
  for answer in ([0,-1] : List Int) do
    for plan in [[true],[false],[false,false],[false,true],[true,false]] do
      if ← trial p plan answer then exits := exits+1 else parks := parks+1
  unless exits == 4 && parks == 6 do bad "coverage"
  IO.println "Echo selected 10 shutdown rounds with 4 exits and 6 park requests."
  IO.println "Plain PC 72 dispatch hit the limit in 6 cases at each budget. Checked 12 explicit reloads."
