import HostTaskRoundAligned
import HostTaskRoundWorkerCut

/-! The same admitted tape reaches the lock with sufficient room.
    The short path has no accepted turn through the callback. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo mutex " ++ msg))

private def entryTurns := List.replicate 6 (1,false) ++ [(1,true),(2,false)]
private def lastTurns := List.replicate 3 (2,false)

private def statsAt (r : Mutex.Table) (x y : Int) : Bool :=
  Tasks.Selection.readCell r 1 .mutex 2 == some (EchoLock.stats x y)

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := Rounds.byteInput
  let worker : Raw.Budget := ⟨106,4⟩
  let some (p,t) := Rounds.checkTurns bs a worker (entryTurns ++ lastTurns) | bad "release"
  let some (.done 14 v) := t.tasks.read 2 | bad "return"
  unless v == Raw.Full.unit && statsAt t 1 0 &&
      Tasks.Selection.readCell t 2 .atomic 3 == some (EchoCounter.word 1) do bad "result"
  unless Rounds.failedRead p root.budget && !Rounds.failedRead p worker &&
      (Rounds.preparedEntry p {a with fid := 7} worker).isNone do bad "dispatch classification"
  for b in [root.budget,worker,⟨700,4⟩] do
    let m := Rounds.scheduled p a b
    let some (_,initial) := Rounds.preparedEntry p a b | bad "setup"
    unless statsAt initial 0 0 && initial.tasks.next == 2 && initial.cells.next == 3 &&
        Tasks.Selection.readCell initial 2 .atomic 3 == some (EchoCounter.word 0) do bad "cells"
    let some r := Rounds.runToWorker p b | bad "worker start"
    let some (.live 14 q) := r.tasks.read 2 | bad "worker"
    unless q.ctrl.ticks == 1 && q.ctrl.live.fid == 7 && q.data.host.world.history.length == 4 &&
        statsAt r 0 0 do bad "entry"
    if b.steps == 64 then
      let .fault .invalid := m.dispatch q | bad "cutoff"
      if (Rounds.drive p b m r lastTurns).isSome then bad "short accepted"
      continue
    let .withLock 1 2 _ := m.dispatch q | bad "trigger"
    let altered := {q with aux := setSlot q.aux 1 (some (.shared (.mutex 3)))}
    let .withLock 3 2 _ := m.dispatch altered | bad "ignored forged handle"
    if (Rounds.payWorker p b m (r.resume 2 14 altered) 2).isSome then bad "unissued mutex"
    unless (Rounds.selectWorker m r 2).isNone &&
      (Rounds.drive p b m r [(2,true)]).isNone do bad "unchecked answer or grant"
    let some u := Rounds.payWorker p b m r 2 | bad "payment"
    let some (.live 14 w) := u.tasks.read 2 | bad "resume"
    unless statsAt u 1 0 && w.ctrl.ticks == 94 && w.data.host.world.history.length == 6 do
      bad "lock result"
    for c in [none,some ⟨.mutex,3,EchoLock.stats 0 0⟩,some ⟨.atomic,2,EchoLock.stats 0 0⟩] do
      if (Rounds.payWorker p b m (r.replaceCell 1 c) 2).isSome then bad "bad cell"
    let top := (2:Int)^64 - 1
    let full := r.replaceCell 1 (some ⟨.mutex,2,EchoLock.stats top top⟩)
    let some saturated := Rounds.payWorker p b m full 2 | bad "full"
    unless statsAt saturated top top do bad "saturation"
    let some last := Rounds.drive p b m u [(2,false),(2,false)] | bad "tail"
    let some (.done 14 _) := last.tasks.read 2 | bad "not finished"
    if (Rounds.payWorker p b m last 2).isSome then bad "worker returned twice"
  if (Rounds.checkTurns (bs ++ [0]) a worker entryTurns).isSome then bad "changed bytes"
  IO.println "Echo replayed the lock at 106 and 700 steps, checked saturation and stopped at 64. Refused missing or mistyped cells, a worker grant, a repeated return and changed bytes."
