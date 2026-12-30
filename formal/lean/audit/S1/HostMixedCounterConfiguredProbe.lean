import HostMixedCounterConfigured

/-! Vary the two oracle answers at real startup clocks. A one-tick
    caller leaves both publications to the service, six ticks split
    them, seven or more fund both. Follow both scheduling alternatives. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Coverage.Transcript.Startup.Reader.Limit.Decision
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo configured " ++ msg))

private def settings (port limit : String) (fd : Int) : Machine.Tape emptyObs := fun n site =>
  let xs := (if n == 0 then port else limit).toUTF8.data.toList
  let r : Host.Reply := if n < 2 then
    ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) (0 : Fin 256)⟩
    else ⟨fd,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

open Coverage.Transcript.Startup.Offset.Alone in
private def evaluate (p : Schema.Program) (a : HostBox.Request emptyObs) (q : Mutex.Start)
    (allowance : Nat) (first second : Bool) (wait : Bool) : IO Unit := do
  let worker : Raw.Budget := ⟨106,4⟩
  let depth := a.budget.depth
  let caller := fun i : Nat => if i == a.next then first else second
  let service := {a with oracle := fun i => !(caller i)}
  let b := {a.budget with steps := q.ctrl.ticks+allowance}
  let rest := FirstWrap.serving p service depth 57 20 worker .configured
  let m := Constructor.machine p b caller rest
  let step := start m q 6
  let paid := (if 1 < allowance then first else !first) &&
    (if 6 < allowance then second else !second)
  if !paid then
    let .one (.exit x) := step | bad "missing refusal"
    unless x == number 2 .U8 do bad "refusal status"
    return
  let .one (.running state) := step | bad "missing grant"
  let some (.live 10 v) := state.tasks.read 1 | bad "parent"
  unless state.cells.next == 3 && v.data.next == a.next+2 &&
    v.ctrl.ticks == q.ctrl.ticks+10 && place machine v.ctrl.live.stack == 25 do bad "cursor"
  let .fork no yes := start m q 9 | bad s!"fork at {depth} frames and {v.ctrl.ticks} ticks"
  for t in [no,yes] do
    let some (.live 10 u) := t.tasks.read 1 | bad "caller lost"
    unless u.data.next == a.next+2 && u.ctrl.ticks == v.ctrl.ticks+(if wait then 26 else 24) do
      bad "fork clock"
  let some (.live 14 child) := yes.tasks.read 2 | bad "missing child"
  unless (no.tasks.read 2).isNone && child.ctrl.ticks == 0 &&
      (store child).locals[0]? == some (number 1 .I64) do bad "child state"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Shallow.Wrap.checked p && FirstWrap.Counter.checked p do bad "source"
  let mut count := 0
  for (port,limit,wait) in [("","",false),("12q","01234",true),
      ("7171","2",true),("65536","-1",false)] do
    for depth in [3,4,8] do
      let req := reference root (settings port limit 1) 400
      let a := {req with budget := {req.budget with depth}, next := depth*7}
      let .handoff q := Entry.Dispatch.start p a | bad "entry"
      unless q.ctrl.ticks ≥ 28 && q.data.next == a.next do bad "handoff"
      let wrong := reference root (settings port limit (-1)) 400
      let .ordinary _ := Entry.Dispatch.start p {wrong with budget := a.budget}
        | bad "negative descriptor"
      for n in [1,2,6,7,18] do
        for first in [false,true] do
          for second in [false,true] do
            evaluate p a q n first second wait
            count := count + 1
  unless count == 240 do bad "test count"
  IO.println "Echo configured 240 allocation choices. Checked 180 refusals, both fork alternatives on 60 grants and 12 negative descriptors."
