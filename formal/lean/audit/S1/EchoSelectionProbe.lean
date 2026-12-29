import EchoParentChoice
import EchoWorkerChoice

/-! The two task carriers use separate pools. Run actual Echo spawn
    dispatch and actual record callbacks with synthetic live frames.
    Check the published payload at each lock acquisition. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow Worker Tasks.Selection
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (why : String) : IO α := throw (IO.userError why)

private def forkDriver (p : Schema.Program) : Tasks.Machine HostSpawn.Snapshot Nat Nat where
  wrap _ x y := x+y
  dispatch q :=
    match EchoSpawn.prepare p q 9 with
    | some a => HostSpawn.issue q (EchoSpawn.request q a)
    | none => .fault 1

private def spawn (p : Schema.Program) : IO Unit := do
  let c : EchoParent.Cells := ⟨1,2,9,by decide⟩
  let parent := c.parent 17 4
  let r : Tasks.Pool HostSpawn.Snapshot Nat :=
    ⟨Tasks.Table.empty.push (.live 10 parent),
      (Tasks.Table.empty.push ⟨.mutex,2,0⟩).push ⟨.atomic,9,0⟩⟩
  let m := forkDriver p
  let some denied := select m r 1 {} | failCase "denial"
  let some (.live 10 back) := denied.tasks.read 1 | failCase "denied parent"
  let some (.optional none) := back.slots 35 | failCase "denial answer"
  unless denied.tasks.next == 2 && (denied.tasks.read 2).isNone do failCase "denial cursor"
  let some granted := select m r 1 {grant := true} | failCase "grant"
  let some (.live 10 up) := granted.tasks.read 1 | failCase "granted parent"
  let some (.optional (some (.task 2))) := up.slots 35 | failCase "worker id"
  let some (.live 14 child) := granted.tasks.read 2 | failCase "child"
  unless granted.tasks.next == 3 && child.grants.cells.length == 2 do failCase "granted rights"
  for i in [:4] do
    unless samePayload (child.slots i) ((c.worker 17 4).slots i) do failCase "capture slots"
  let corrupt := {parent with grants := {cells := [c.mu]}}
  let wrong := r.resume 1 10 corrupt
  if (select m wrong 1 {grant := true}).isSome || (select m r 2 {}).isSome then
    failCase "unowned cell or nonexistent worker"

private def event (id got put : Nat) : Capture.Event :=
  let s := Goal.EchoStart.initialized 8 1
  let s := Goal.EchoReceive.put s 16 (number got .U64)
  let s := Goal.EchoReceive.put s 17 (number put .U64)
  ⟨id,s,⟨List.replicate got 65,List.replicate put 65,1⟩⟩

private def frame (e : Capture.Event) := EchoLockStep.worker 1 2 9 e.store

/-- This request never uses a program lookup. Only the lock case of
    Stacks.request is dispatched, with an explicit root continuation. -/
private def model : EchoLock.Model where
  lookup _ := ⟨.skip,fun _ => False,fun _ _ _ => False,false⟩
  order := measureOrder fun _ => 0

private def lockDriver (p : Schema.Program) (op : Stmt) : EchoLock.Machine where
  wrap _ x _ := x
  dispatch
    | .go s _ k => EchoLock.request model p ⟨26,2⟩ 26 op s k
    | .pop .. => .ret Full.unit

private def checked (p : Schema.Program) (op : Stmt) (e : Capture.Event)
    (old : EchoLock.V) (c : Choice EchoLock.V) : Bool := Id.run do
  let some q := EchoLock.capture p op (frame e) | return false
  let some (_,write,x) := c.lock | return false
  let .ok (y,v) := EchoLock.run p ⟨26,2⟩ 26 q old | return false
  return write == y && x == v

private def updates (p : Schema.Program) (op : Stmt) (reverse : Bool) : IO Unit := do
  let a := event 2 4 1
  let b := event 3 5 3
  let stop := Tasks.Thread.live 10 (Stacks.Stack.pop (frame a) .next .root)
  let tasks := ((Tasks.Table.empty.push stop).push (.live 7 (.go (frame a) .skip .root))).push
    (.live 7 (.go (frame b) .skip .root))
  let cells := (Tasks.Table.empty.push ⟨.mutex,2,EchoLock.stats 0 0⟩).push ⟨.atomic,9,number 0 .U64⟩
  let initial : EchoLock.Pool := ⟨tasks,cells⟩
  let driver := lockDriver p op
  let mut current := initial
  let mut x := 0
  let mut y := 0
  let mut actions := []
  for e in (if reverse then [b,a] else [a,b]) do
    let some ⟨.mutex,2,old⟩ := current.cells.read 1 | failCase "current mutex"
    let choice := Capture.answer e x y
    unless old == tally x y && checked p op e old choice do failCase "lock evidence"
    if checked p op e old (Capture.answer e (x+1) y) then failCase "forged tally"
    let wrong := current.replaceCell 1 (some ⟨.mutex,3,old⟩)
    if (select driver wrong e.task choice).isSome || (select driver current e.task {}).isSome then
      failCase "wrong mutex tag or missing callback result"
    let some successor := select driver current e.task choice | failCase "lock"
    let some (.live 7 (.pop _ .next .root)) := successor.tasks.read e.task | failCase "resume"
    x := x + e.record.received.length
    y := y + e.record.acknowledged.length
    current := successor
    actions := (e.task,choice)::actions
  let some finalPool := Tasks.Selection.replay driver initial actions.reverse | failCase "replay"
  let some ⟨.mutex,2,value⟩ := finalPool.cells.read 1 | failCase "final cell"
  unless value == EchoLock.stats 9 4 do failCase "final tally"

def main (paths : List String) : IO Unit := do
  let [file] := paths | failCase "expected Echo"
  let some p := Goal.EchoReceive.decode (← IO.FS.readBinFile file).data.toList | failCase "decode"
  unless EchoTransfer.check p && EchoLock.Record.recognized p do failCase "program"
  spawn p
  let some g := p.fns[7]? | failCase "worker"
  let some pos := EchoLockStep.position g | failCase "loop"
  let some (op,_) := machine.fetch pos.cur | failCase "callback"
  updates p op false
  updates p op true
  IO.println ("Echo scheduler choices, both fork outcomes, two worker orders, 9 received and 4 sent, " ++
    "14 invalid selections and callback edits rejected")
