import HostMixedShallowConfigured

/-! Compare two-frame runs to a separately executed taller reader.
    Opposite policies at nonzero cursors exercise both publication
    boundaries and both installed drivers. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Alone
open Coverage.Transcript.Startup.Reader.Limit.Decision
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo lowered choices " ++ msg))

private def tape (a b : Int) : Machine.Tape emptyObs := fun n site =>
  let r : Host.Reply := if n < 2 then ⟨if n == 0 then a else b,List.replicate 8 53⟩
    else ⟨1,[]⟩
  if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs site.call site.initial

private def dispatch (p : Schema.Program) (a : Mutex.Start) (req service : HostBox.Request emptyObs)
    (mode : OptionStep.Mode) (width turns : Nat) :=
  let d := FirstWrap.serving p service req.budget.depth 0 width root.budget mode
  start (Constructor.machine p req.budget req.oracle d) a turns

private def parent (t : Mutex.Table) : IO Mutex.Start := do
  let some (.live 10 v) := t.tasks.read 1 | bad "missing parent"
  unless t.tasks.next == 2 && (t.tasks.read 2).isNone do bad "unexpected task"
  return v

private def compare (low high : Mutex.Table) (clock cursor : Nat) : IO Unit := do
  let a ← parent low
  let b ← parent high
  unless a.data.host.calls.room == 1 && b.data.host.calls.room == 2 &&
      a.ctrl.ticks == clock && b.ctrl.ticks == clock && a.data.next == cursor &&
      b.data.next == cursor && a.data.stock == b.data.stock &&
      a.data.host.world.history == b.data.host.world.history &&
      (store a).locals == (store b).locals do bad "trimmed state"
  for t in [low,high] do
    let some ⟨.mutex,2,stats⟩ := t.cells.read 1 | bad "mutex"
    let v ← parent t
    let some (.shared (.mutex 1)) := v.aux 12 | bad "first handle"
    unless stats == EchoLock.stats 0 0 && (v.aux 9).isNone do bad "mutex value"

private def check (p : Schema.Program) (a : Mutex.Start) (req service : HostBox.Request emptyObs)
    (mode : OptionStep.Mode) (first second : Bool) : IO Nat := do
  let z := Shallow.Choice.funded req service a.ctrl.ticks
  unless z.oracle req.next == first && z.oracle (req.next+1) == second &&
      z.oracle (req.next+2) == req.oracle (req.next+2) do bad "policy"
  let .handoff b := Entry.Dispatch.start p z | bad "reference handoff"
  let small := dispatch p a req service mode 3
  let high := dispatch p b z z mode 3
  let turns := if first then 6 else 3
  let .one (.fault .limit) := dispatch p a req service mode 1 turns | bad "unfunded service"
  unless first do
    for steps in [small 3,high 3] do
      let .one (.exit v) := steps | bad "mutex refusal"
      unless v == number 2 .U8 do bad "first status"
    return 0
  let .one (.running left) := small 3 | bad "first grant"
  let .one (.running right) := high 3 | bad "tall first grant"
  compare left right (a.ctrl.ticks+5) (req.next+1)
  unless second do
    for steps in [small 6,high 6] do
      let .one (.exit v) := steps | bad "counter refusal"
      unless v == number 2 .U8 do bad "second status"
    return 1
  let .one (.running after) := small 6 | bad "second grant"
  let .one (.running expected) := high 6 | bad "tall second grant"
  compare after expected (a.ctrl.ticks+10) (req.next+2)
  for t in [after,expected] do
    let v ← parent t
    let some (.shared (.atomic 2)) := v.aux 17 | bad "second handle"
    let some ⟨.atomic,3,word⟩ := t.cells.read 2 | bad "counter"
    unless t.cells.next == 3 && word == EchoCounter.word 0 && (v.aux 14).isNone &&
        place machine v.ctrl.live.stack == 25 do bad "listener state"
  return 2

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Shallow.Wrap.checked p && FirstWrap.Counter.checked p do bad "source"
  let mut denied := 0
  let mut dropped := 0
  let mut granted := 0
  for (a,b) in [(0,0),((-4095 : Int),6)] do
    for cursor in [0,23] do
      let start := {root with budget := ⟨400,2⟩,fuel := 512,next := cursor}
      let rs := tape a b
      let .handoff v := Entry.Dispatch.start p (HostReserve.VC.actual start (fun _ => true) rs)
        | bad "first handoff"
      for n in [1,2,6,7,17] do
        for x in [false,true] do
          for y in [false,true] do
            let o := fun i => if i == cursor then x else if i == cursor+1 then y else false
            let input := {start with budget := ⟨v.ctrl.ticks+n,2⟩}
            let req := HostReserve.VC.actual input o rs
            let service := {req with budget := ⟨1,2⟩,next := cursor+17,oracle := fun i => !(o i)}
            let .handoff u := Entry.Dispatch.start p req | bad "caller handoff"
            for mode in [OptionStep.Mode.recorded,.configured] do
              let outcome ← check p u req service mode (if n > 1 then x else !x)
                (if n > 6 then y else !y)
              if outcome == 0 then denied := denied+1
              else if outcome == 1 then dropped := dropped+1
              else granted := granted+1
  unless (denied,dropped,granted) == (80,40,40) do bad "counts"
  IO.println "Echo depth two 80 first refusals, 40 counter refusals and 40 continuations. Rejected 160 short service turns."
