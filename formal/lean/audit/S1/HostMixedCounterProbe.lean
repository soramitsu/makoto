import HostMixedCounterReady

/-! Run the mixed driver on the live task table through the first
    switch and both counter turns. The option action has a separate
    allowance. Vary the caller's funding, oracle index, depth and
    second allocation answer. Inspect the unconsumed option at 15. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup
open Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo counter " ++ msg))

private def obs : Machine.Obs := fun _ _ => [37]
private def envTape (left right : Host.Reply) (fd : Int) : Machine.Tape obs := fun n site =>
  let r : Host.Reply := if n == 0 then left else if n == 1 then right else ⟨fd,[]⟩
  if ok : Host.Admitted obs site.call site.initial r then ⟨r,ok⟩
  else Host.fallback obs site.call site.initial

open Reader.Limit.Decision

private def service (p : Schema.Program) (b : Raw.Budget) : Driver obs where
  dispatch := FirstWrap.action p b
  wrap _ v _ := v

private def live (t : Pool obs) : IO (Node obs) := do
  let some (.live 10 a) := t.tasks.read 1 | bad "parent slot"
  unless (t.tasks.read 2).isNone && t.tasks.next == 2 do bad "extra task"
  return a

private def turn (m : Driver obs) (t : Pool obs) : IO (Pool obs) := do
  let some u := Tasks.Selection.select m t 1 {} | bad "turn"
  return u

private def shared (v : Node obs) : IO Unit := do
  let some (.shared (.mutex 1)) := v.aux 12 | bad "lost mutex"

private def check (p : Schema.Program) (req : HostBox.Request obs)
    (n : Nat) (accept : Bool) : IO Unit := do
  let .handoff a := Entry.Dispatch.start p req | bad "handoff"
  let m := Constructor.machine p req.budget req.oracle (service p ⟨1024,req.budget.depth⟩)
  let first ← turn m (Offset.Alone.freshTable a)
  let second ← turn m first
  let third ← turn m second
  let here ← live third
  shared here
  unless here.ctrl.ticks == a.ctrl.ticks+5 && here.data.next == req.next+1 &&
      Raw.Full.place Raw.machine here.ctrl.live.stack == 18 && third.cells.next == 2 do
    bad "counter initial state"
  let expected := FirstWrap.Counter.resume p req here third
  let endTable ← if n ≤ 5 then do
      if (Constructor.make p req.budget here).isSome then bad "unfunded constructor"
      pure third
    else do
      let fourth ← turn m third
      let ready ← live fourth
      shared ready
      let some (.atomic 2) := ready.aux 13 | bad "fresh counter"
      unless ready.ctrl.ticks == a.ctrl.ticks+6 && ready.data.next == req.next+1 &&
          Raw.Full.place Raw.machine ready.ctrl.live.stack == 19 do bad "counter registration"
      if n == 6 then
        if (Constructor.wrapper p req.budget ready).isSome then bad "unfunded wrapper"
        pure fourth
      else turn m fourth
  let v ← live endTable
  let wanted ← live expected
  shared v
  let some ⟨.mutex,2,stats⟩ := endTable.cells.read 1 | bad "first cell"
  unless stats == EchoLock.stats 0 0 && endTable.cells.next == expected.cells.next &&
      v.ctrl.ticks == wanted.ctrl.ticks && v.data.next == wanted.data.next &&
      v.data.stock == a.data.stock && v.data.host.world.history.length == 3 &&
      (CellStep.store v).locals == (CellStep.store wanted).locals do bad "resumed table"
  if n ≤ 5 then
    unless (endTable.cells.read 2).isNone && endTable.cells.next == 2 do bad "early allocation"
  else
    let some ⟨.atomic,3,word⟩ := endTable.cells.read 2 | bad "second cell"
    unless word == EchoCounter.word 0 && endTable.cells.next == 3 do bad "second payload"
    if n > 6 then
      unless v.ctrl.ticks == a.ctrl.ticks+7 && v.data.next == req.next+2 &&
          (v.aux 13).isNone && Raw.Full.place Raw.machine v.ctrl.live.stack == 20 do
        bad "wrapper cursor"
      for z in [v,wanted] do
        match z.aux 14 with
        | some (.optional none) => if accept then bad "refused grant"
        | some (.optional (some (.shared (.atomic 2)))) => unless accept do bad "granted refusal"
        | _ => bad "option"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless Receipts.Listener.onProgram p && FirstWrap.Counter.checked p do bad "source"
  let some f := p.fns[10]? | bad "main"
  let some (stmt :: rest) := f.body | bad "body"
  let source := stmt :: rest
  for pc in [13,14] do
    let wrong := {f with body := some (source.set pc stmt)}
    if FirstWrap.Counter.checked {p with fns := p.fns.set 10 wrong} then bad "edited site"
  for id in [23,33] do
    let some g := p.fns[id]? | bad "builtin"
    let wrong := {g with body := some []}
    if FirstWrap.Counter.checked {p with fns := p.fns.set id wrong} then bad "body"
  let mut pending := 0
  let mut raw := 0
  let mut granted := 0
  let mut refused := 0
  let missing : Host.Reply := ⟨-4095,List.replicate 8 255⟩
  let digits : Host.Reply := ⟨5,[54,53,53,51,53,7,8,9]⟩
  for (left,right) in [(digits,missing),(missing,digits)] do
    for depth in [3,8] do
      for cursor in [0,23] do
        let tape := envTape left right (if cursor == 0 then 1 else 9223372036854775807)
        for accept in [false,true] do
          let oracle := fun i => if i == cursor then true else if i == cursor+1 then accept else !accept
          let start := {root with budget := ⟨1024,depth⟩,fuel := 512,next := cursor}
          let .handoff first := Entry.Dispatch.start p (HostReserve.VC.actual start oracle tape) |
            bad "initial handoff"
          for n in [2,5,6,7,13] do
            let input := {start with budget := ⟨first.ctrl.ticks+n,depth⟩}
            check p (HostReserve.VC.actual input oracle tape) n accept
            if n ≤ 5 then pending := pending+1
            else if n == 6 then raw := raw+1
            else if accept then granted := granted+1
            else refused := refused+1
  unless (pending,raw,granted,refused) == (32,16,16,16) do bad "counts"
  IO.println "Echo counter 32 pending constructors, 16 registered counters, 16 grants and 16 refusals. Checked both cells and the allocator cursor. Rejected 4 source changes."
