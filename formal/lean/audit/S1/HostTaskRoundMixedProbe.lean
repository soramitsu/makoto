import HostTaskRoundMixed

/-! Replay whole schedules and also cut them at each boundary. Check
    the task identifiers, completed results, clock and shared counter. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo mixed schedule " ++ msg))

private def checkPool (r : Mutex.Table) (es : List Rounds.Event) (doneIds : List Nat)
    (ticks : List (Nat × Nat)) (n : Nat) : IO Unit := do
  let ds := Rounds.account [] es
  let top := 2 + Rounds.grants ds
  unless Rounds.synchronized r (Rounds.ending ⟨0,0,0⟩ ds) &&
    r.tasks.next == top && top == 2 + doneIds.length + ticks.length &&
    (r.tasks.read 0).isNone && (r.tasks.read top).isNone &&
    Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word n) do bad "inventory"
  for i in doneIds do
    let some (.done 14 v) := r.tasks.read i | bad "lost result"
    unless v == Raw.Full.unit do bad "wrong result"
  for (i,tick) in ticks do
    let some (.live 14 q) := r.tasks.read i | bad "lost worker"
    unless q.ctrl.ticks == tick do bad "wrong worker time"

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := {Growth.input with budget := {root.budget with steps := 300}}
  let es : List Rounds.Event := [.parent true 0,.worker 2,.parent false 0,.worker 2,
    .parent true 0,.worker 3,.worker 2,.parent true 0,.worker 4,.worker 3,
    .parent false 0,.worker 3,.worker 4,.worker 4]
  let some (p,t) := Rounds.interleave bs a es | bad "whole replay"
  checkPool t es [2,3,4] [] 5
  let some r := Rounds.series p a [] | bad "setup"
  let m := Rounds.fullDriver p a
  for (i,n,doneIds,ticks) in ([
      (0,0,[],[]),(1,0,[],[(2,0)]),(2,0,[],[(2,1)]),(3,1,[],[(2,1)]),
      (4,2,[],[(2,20)]),(5,2,[],[(2,20),(3,0)]),(6,2,[],[(2,20),(3,1)]),
      (7,2,[2],[(3,1)]),(8,2,[2],[(3,1),(4,0)]),(9,2,[2],[(3,1),(4,1)]),
      (10,3,[2],[(3,20),(4,1)]),(11,4,[2],[(3,20),(4,1)]),
      (12,4,[2,3],[(4,1)]),(13,5,[2,3],[(4,20)]),(14,5,[2,3,4],[])
    ] : List (Nat × Nat × List Nat × List (Nat × Nat))) do
    let front := es.take i
    let some mid := Rounds.runMix m r [] front | bad s!"cut {i}"
    checkPool mid front doneIds ticks n
    let ds := Rounds.account [] front
    let some last := Rounds.runMix m mid ds (es.drop i) | bad "suffix"
    checkPool last es [2,3,4] [] 5
    for j in [0,1,2 + Rounds.grants ds] ++ doneIds do
      if (Rounds.runMix m mid ds [.worker j]).isSome then bad "unissued or done slot"
    if (Rounds.runMix m mid ds [.parent true 1]).isSome then bad "wrong retries"
  if (Rounds.interleave (bs ++ [0]) a es).isSome then bad "trailing byte"
  IO.println "Echo replayed 5 parent rounds and 9 worker turns at all 15 cuts. Preserved 3 results and counter 5. Refused unissued and completed workers, wrong retry counts and trailing data."
