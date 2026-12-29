import EchoPoolTerminal

/-! Exercise one final finite service visit through the parent return.
    Synthetic replies are checked against both decoded close sites.
    No network access is needed. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow Worker Worker.Joint
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)
private def obs : Machine.Obs := fun _ _ => []
private def replies (x y : Int) : Machine.Tape obs := fun i a =>
  let r : Host.Reply := ⟨if i == 0 then x else y,[]⟩
  if ok : Host.Admitted obs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback obs a.call a.initial

private def ids : EchoParent.Cells := ⟨1,2,9,by decide⟩
private def pool (old : Int) : Joint.Pool :=
  let root := start ids 17 1
  ⟨Tasks.Table.empty.push (.live 10 root),
    (Tasks.Table.empty.push ⟨.mutex,2,tally 0 0⟩).push ⟨.atomic,9,EchoCounter.word old⟩⟩

private def sample : Capture.Event :=
  let s := Goal.EchoStart.initialized 17 1
  let s := Goal.EchoReceive.put s 16 (number 4 .U64)
  let s := Goal.EchoReceive.put s 17 (number 3 .U64)
  ⟨2,s,⟨List.replicate 4 65,List.replicate 3 65,1⟩⟩

private def advance (m : Joint.Driver) (r : Joint.Pool) (i : Nat)
    (answer : Option Full.Value := none) : IO Joint.Pool := do
  let some out := Tasks.Selection.select m r i {answer} | bad s!"no step at {i}"
  return out

private def returning (m : Joint.Driver) (r : Joint.Pool) : Bool := Id.run do
  let some (.live 10 t) := r.tasks.read 1 | return false
  let .ret v := m.dispatch t | return false
  return v == number 0 .U8

private def test (p : Schema.Program) (g f : Func) (a : EchoCounter.Site → Stmt)
    (op : Stmt) (old x y : Int) (post : Bool) : IO Unit := do
  let cap := old + 1
  let some s := Calls.prepare p g [] | bad "parent"
  let slots := (((s.locals.set 3 (number cap .U64)).set 5 (number 11 .I64)).set 21
    (number 1 .U64)).set 22 (number cap .U64)
  let s := {s with locals := slots.set 27 (number 17 .I64)}
  let input := replies x y
  let worker : Machine.Memory obs :=
    ⟨Calls.boot f 7 (Goal.EchoStart.initialized 17 1) ⟨50,2⟩,Effects.World.finite [],input⟩
  let .ok finishWorker := Machine.perform p worker EchoClose.close | bad "worker close"
  unless finishWorker.data.calls.live.store.locals[33]? == some (number x .I64) do bad "socket result"
  let parent : Machine.Memory obs :=
    ⟨Calls.boot g 10 (Listener.stopped s) ⟨50,2⟩,finishWorker.data.world,finishWorker.data.tape⟩
  let .ok close := Machine.perform p parent Listener.close | bad "listener close"
  let .ok kept := Machine.perform p close.data Listener.save | bad "listener result"
  let poll := kept.data.calls.live.store
  unless poll.locals == (Listener.saved s y).locals && kept.data.world.history.length == 2 do
    bad "close sequence"
  let events := if post then [sample] else []
  let ctx : Joint.Context := ⟨p,op,ids,events,⟨26,2⟩,26,blocked⟩
  let a : Joint.Tail := ⟨g,poll,a,x,y⟩
  let m := service ctx a
  if post then
    let some requestAtLock := EchoLock.capture p op (EchoLockStep.worker 1 2 9 sample.store)
      | bad "callback operands"
    let .ok (stats,v) := EchoLock.run p ⟨26,2⟩ 26 requestAtLock (tally 0 0) | bad "callback"
    unless stats == tally 4 3 && v == Full.unit do bad "callback reply"
  let some granted := Tasks.Selection.replay m (pool old) (choices 2 0 0 events)
    | bad "combined grant and reports"
  let detached ← advance m granted 1
  let listener ← advance m detached 1 (some (number y .I64))
  let early ← advance m listener 1
  if returning m early then bad "early success"
  let closedWorker ← advance m granted 2 (some (number x .I64))
  let wrong := closedWorker.replaceCell 2 (some ⟨.atomic,8,EchoCounter.word old⟩)
  if (Tasks.Selection.select m wrong 2 {}).isSome then bad "wrong atomic"
  let bumped ← advance m closedWorker 2
  let awake ← advance m bumped 2 (some Full.unit)
  let done ← advance m awake 2
  let some (.done 14 unitOut) := done.tasks.read 2 | bad "worker result"
  unless unitOut == Full.unit do bad "worker return value"
  let some (.live 10 pre) := done.tasks.read 1 | bad "waiting parent"
  let some (some 2,_) := EchoDetach.run p pre.snapshot | bad "detach call"
  let released ← advance m done 1
  let some (.live 10 parentOut) := released.tasks.read 1 | bad "parent continuation"
  if !parentOut.snapshot.grants.workers.isEmpty ||
      (EchoDetach.run p parentOut.snapshot).isSome then bad "second detach"
  let some slotsOut := EchoTransfer.endSlots parentOut.snapshot.slots | bad "drop parent handles"
  unless (slotsOut 12).isNone && (slotsOut 17).isNone do bad "retained handles"
  let waiting ← advance m released 1 (some (number y .I64))
  let polled ← advance m waiting 1
  let some (.done 14 _) := polled.tasks.read 2 | bad "lost worker"
  let some ⟨.mutex,2,stats⟩ := polled.cells.read 1 | bad "mutex"
  let some ⟨.atomic,9,count⟩ := polled.cells.read 2 | bad "completion"
  unless stats == (if post then tally 4 3 else tally 0 0) && count == EchoCounter.word cap &&
      returning m polled do bad "completed shutdown"

def main (paths : List String) : IO Unit := do
  let [path] := paths | bad "expected Echo"
  let some p := Goal.EchoReceive.decode (← IO.FS.readBinFile path).data.toList | bad "decode"
  let some g := p.fns[10]? | bad "parent"
  let some f := p.fns[7]? | bad "worker"
  let some a := EchoCounter.locations p | bad "atomic sites"
  let some pos := EchoLockStep.position f | bad "loop"
  let some (op,_) := Raw.machine.fetch pos.cur | bad "lock"
  unless EchoTransfer.check p && Listener.accepts p g && EchoClose.accepts p &&
      EchoParent.verify p && EchoLock.Record.recognized p do bad "release"
  let some body := g.body | bad "missing parent body"
  let some old := body[27]? | bad "last return"
  for i in [22,23,25,26,27] do
    let edit := {g with body := some (body.set i ⟨.Break 0,old.site,old.span⟩)}
    if Listener.accepts p edit then bad s!"changed parent site {i}"
  test p g f a op 0 0 0 false
  test p g f a op 2 (-1) 0 true
  test p g f a op (2^64-2) 0 (-1) true
  IO.println ("Echo terminal pool, 3 worker returns and detaches, 6 socket closes, 3 parent exits, " ++
    "early polls, changed atomics, repeated detach and 5 parent edits rejected")
