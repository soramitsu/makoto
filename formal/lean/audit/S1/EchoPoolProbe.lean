import EchoPoolRun

/-! Use one task and cell table throughout each synthetic prefix. The
    unrelated slot at id 2 and the atomic retain their initial values while
    task 3 executes the captured callback stores in the supplied order. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow Worker Worker.Joint
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)
private def cellIds : EchoParent.Cells := ⟨1,2,9,by decide⟩

private def initialPool (x y : Nat) : Joint.Pool :=
  let root := start cellIds 17 4
  let tasks := (Tasks.Table.empty.push (.live 10 root)).push (.done 6 (number 53 .U8))
  let cells := (Tasks.Table.empty.push ⟨.mutex,2,tally x y⟩).push ⟨.atomic,9,number 21 .U64⟩
  ⟨tasks,cells⟩

private def sample (got put : Nat) : Capture.Event :=
  let s := Goal.EchoStart.initialized 17 4
  let s := Goal.EchoReceive.put s 16 (number got .U64)
  let s := Goal.EchoReceive.put s 17 (number put .U64)
  ⟨3,s,⟨List.replicate got 65,List.replicate put 65,1⟩⟩

private def trial (p : Schema.Program) (op : Stmt) (x y : Nat) (events : List Capture.Event) :
    IO Unit := do
  let ctx : Joint.Context := ⟨p,op,cellIds,events,⟨26,2⟩,26,fun _ => .fault ⟨10,0,"end",1⟩⟩
  let driver := Joint.machine ctx
  let r := initialPool x y
  let some denied := Tasks.Selection.select driver r 1 {} | bad "denial"
  if (Tasks.Selection.select driver denied 3 {}).isSome then bad "worker after denial"
  let some fork := Tasks.Selection.select driver r 1 {grant := true} | bad "spawn"
  let some (.live 14 ⟨q,.enter⟩) := fork.tasks.read 3 | bad "fresh worker"
  for i in [:4] do
    unless samePayload (q.slots i) ((cellIds.worker 17 4).slots i) do bad "child captures"
  let broken := {q with slots := setSlot q.slots 1 none}
  if (Tasks.Selection.select driver (fork.resume 3 14 ⟨broken,.enter⟩) 3 {}).isSome then
    bad "missing mutex"
  let some opened := Tasks.Selection.select driver fork 3 {} | bad "entry"
  let mut current := opened
  let mut rx := x
  let mut tx := y
  for e in events do
    let some (.live 14 ⟨_,.reports (first::_)⟩) := current.tasks.read e.task | bad "current worker"
    unless Capture.agrees p op 1 2 9 3 first do bad "wrong report"
    let some ⟨.mutex,2,old⟩ := current.cells.read 1 | bad "mutex"
    unless old == tally rx tx do bad "stale count"
    let some callback := EchoLock.capture p op (EchoLockStep.worker 1 2 9 first.store)
      | bad "capture"
    let .ok (actual,v) := EchoLock.run p ⟨26,2⟩ 26 callback old | bad "record execution"
    let choice := Capture.answer e rx tx
    let some (_,expected,returned) := choice.lock | bad "choice"
    unless actual == expected && v == returned do bad "inadmissible update"
    let wrong := current.replaceCell 1 (some ⟨.mutex,3,old⟩)
    if (Tasks.Selection.select driver wrong 3 choice).isSome ||
        (Tasks.Selection.select driver current 2 choice).isSome ||
        (Tasks.Selection.select driver current 3 {}).isSome then bad "invalid selection"
    let some out := Tasks.Selection.select driver current 3 choice | bad "callback"
    current := out
    rx := rx + e.record.received.length
    tx := tx + e.record.acknowledged.length
  let some out := Tasks.Selection.replay driver r (choices 3 x y events) | bad "full replay"
  for finalPool in [current,out] do
    let some (.live 10 ⟨parent,.parent⟩) := finalPool.tasks.read 1 | bad "parent"
    let some (.optional (some (.task 3))) := parent.slots 35 | bad "parent result"
    let some (.done 6 v) := finalPool.tasks.read 2 | bad "unrelated task"
    let some (.live 14 ⟨worker,.reports []⟩) := finalPool.tasks.read 3 | bad "reports"
    let some ⟨.mutex,2,t⟩ := finalPool.cells.read 1 | bad "mutex result"
    let some ⟨.atomic,9,a⟩ := finalPool.cells.read 2 | bad "atomic result"
    unless v == number 53 .U8 && finalPool.tasks.next == 4 && a == number 21 .U64 &&
        t == tally rx tx && worker.grants.cells.length == 2 &&
        parent.grants.workers == [(3,14)] do bad "ownership, frame or total"

def main (paths : List String) : IO Unit := do
  let [path] := paths | bad "expected Echo"
  let some p := Goal.EchoReceive.decode (← IO.FS.readBinFile path).data.toList | bad "decode"
  unless EchoTransfer.check p && EchoLock.Record.recognized p do bad "release"
  let some f := p.fns[7]? | bad "worker"
  let some point := EchoLockStep.position f | bad "loop"
  let some (op,_) := Raw.machine.fetch point.cur | bad "lock site"
  trial p op 0 0 []
  trial p op 0 0 [sample 4 0,sample 1 5]
  trial p op (2^64-2) (2^64-3) [sample 9 8]
  IO.println ("Echo joint pool, 3 grants and closure entries, 3 callbacks including saturation, " ++
    "unchanged parent, atomic and prior task, 15 invalid selections rejected")
