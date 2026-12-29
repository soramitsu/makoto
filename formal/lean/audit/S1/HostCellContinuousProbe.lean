import HostCellContinuousProgram

open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxRecDepth 8192


private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo complete " ++ msg))

private def step (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m r i {grant := true} | failTest s!"stalled task {i}"
  return u

private def thread (r : Mutex.Table) : IO Mutex.Start := do
  let some (.live 14 q) := r.tasks.read 2 | failTest "lost worker"
  return q

private def payload (lf : Nat) : Host.Bytes :=
  List.replicate (lf-1) 70 ++ [10] ++ List.replicate (4096-lf) 10

private def input (n lf : Nat) (ack : Int) : HostLive.Machine.Tape emptyObs := fun i a =>
  let r : Host.Reply := match i with
    | 0 => ⟨n,payload lf⟩
    | 1 => ⟨ack,[]⟩
    | _ => ⟨-1,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs a.call a.initial


open Continuous (applyAt beginWorker)

private def trial (p : Schema.Program) (table : Mutex.Table)
    (n lf : Nat) (ack : Int) (count tick sent : Nat) : IO Nat := do
  let w ← thread table
  let b : Raw.Budget := ⟨tick + 27,4⟩
  let start := beginWorker b w (input n lf ack)
  let a := table.resume 2 14 start
  let some out := applyAt p b count a 2 | failTest "window"
  let u ← thread out
  let finalTime := u.ctrl.ticks
  let some (.shared (.mutex 1)) := u.aux 1 | failTest "mutex"
  let some (.shared (.atomic 2)) := u.aux 2 | failTest "atomic"
  unless (store u).locals[16]? == some (number n .U64) &&
      (store u).locals[17]? == some (number sent .U64) && u.ctrl.live.fid == 7 &&
      u.ctrl.saved.length == 1 && u.data.host.calls.room == 2 && u.data.next == w.data.next &&
      Tasks.Selection.readCell out 1 .mutex 2 == some (EchoLock.stats n sent) &&
      Tasks.Selection.readCell out 2 .atomic 3 == some (EchoCounter.word 0) &&
      finalTime == tick + 1 + 23 && finalTime ≤ b.steps do failTest s!"charge {finalTime}, expected {tick+24}"
  return finalTime

private def invalid (p : Schema.Program) (table : Mutex.Table) : IO Unit := do
  let w ← thread table
  let b : Raw.Budget := ⟨97,4⟩
  let prepare := fun (limit : Raw.Budget) => beginWorker limit w (input 1 1 0)
  let a := table.resume 2 14 (prepare b)
  for budget in [root.budget,⟨96,4⟩,⟨97,3⟩] do
    if (applyAt p budget 82 (table.resume 2 14 (prepare budget)) 2).isSome then
      failTest "insufficient reserve"
  for frames in [a.replaceCell 1 none,
      a.replaceCell 1 (some ⟨.mutex,2,EchoLock.stats 0 1⟩),
      a.replaceCell 1 (some ⟨.atomic,2,EchoLock.stats 0 0⟩),
      table.resume 2 14 {prepare b with aux := fun _ => none}] do
    if (applyAt p b 82 frames 2).isSome then failTest "bad live cell"
  for count in [1,81,83] do
    if (applyAt p b count a 2).isSome then failTest "wrong length"
def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Decision.inspect bs | failTest "reviewed input"
  unless Nested.check p do failTest "program checks"
  let m := Nested.After.PostCount.machine p
  let mut a := s.firstPool
  for _ in [:8] do a ← step m a 1
  let left ← step m a 2
  let right ← step m (← step m a 1) 2
  for order in [left,right] do
    let _ ← trial p order 1 1 0 82 70 0
    let _ ← trial p order 1 1 1 111 87 1
    let _ ← trial p order 7 2 1 121 98 1
    let _ ← trial p order 6 7 0 164 119 0
  invalid p left
  IO.println "Echo recorded 8 worker paths at ticks 94, 111, 122 and 143 on one clock."
  IO.println "Echo refused 3 insufficient reserves, 4 missing or invalid mutex states and 3 wrong trace lengths."
