import HostTaskRoundSelect

/-! Two real workers take turns after the middle launch is denied.
    Test rejection of new tasks and reaping even when the underlying
    selector can perform those operations on the same task table. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo worker frame " ++ msg))

private def counter (r : Mutex.Table) (n : Nat) : Bool :=
  Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word n)

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := {Growth.input with budget := {root.budget with steps := 300}}
  let ds := [(true,0),(false,0),(true,0)]
  let some (p,r) := Rounds.release bs a ds | bad "schedule"
  let m := Rounds.fullDriver p a
  let stamp := Rounds.ending ⟨0,0,0⟩ ds
  unless counter r 1 && (Rounds.selectWorker m r 1).isNone &&
      (Rounds.selectWorker m r 4).isNone do bad "initial selection"
  let mut pool := r
  let mut n := 1
  for (i,tick) in [(2,0),(3,0),(2,1),(3,1),(3,20),(2,20)] do
    let some (.live 14 q) := pool.tasks.read i | bad "worker missing"
    unless q.ctrl.ticks == tick && q.ctrl.live.fid == (if tick == 0 then 14 else 7) &&
        q.data.host.world.history.length == (if i == 2 then 4 else 7) + (if tick == 20 then 2 else 0)
        do bad "clock or history"
    match tick,m.dispatch q with
    | 0,.next _ =>
      let fork := {m with dispatch := fun _ => .spawn 14 q (fun _ => q)}
      unless (Tasks.Selection.select fork pool i {grant := true}).isSome &&
          (Rounds.workerChoice fork pool i {grant := true}).isNone do bad "spawn"
      let host := {m with dispatch := fun _ => .host (fun _ => True) (fun _ => q)}
      unless (Rounds.selectWorker host pool i).isNone do bad "invented host answer"
    | 1,.atomic 2 3 _ =>
      unless (Rounds.selectWorker m (pool.replaceCell 2 none) i).isNone do bad "missing counter"
      n := n + 1
    | 20,.ret x =>
      unless x == Raw.Full.unit do bad "return value"
      if i == 2 then
        let join := {m with dispatch := fun _ => .join 3 14 (fun _ => q)}
        unless (Tasks.Selection.select join pool i {}).isSome &&
            (Rounds.selectWorker join pool i).isNone do bad "reaping"
    | _,_ => bad "action"
    let some t := Rounds.selectWorker m pool i | bad "stalled"
    unless Rounds.synchronized t stamp && t.tasks.next == 4 && counter t n &&
        Tasks.Selection.readCell t 1 .mutex 2 == Tasks.Selection.readCell r 1 .mutex 2 do
      bad "parent or shared state"
    if tick == 20 then
      let some (.done 14 x) := t.tasks.read i | bad "result missing"
      unless x == Raw.Full.unit && (Rounds.selectWorker m t i).isNone do bad "repeated return"
    pool := t
  for i in [2,3] do
    let some (.done 14 _) := pool.tasks.read i | bad "lost worker"
  IO.println "Echo interleaved 6 moves of workers 2 and 3 through both returns. Refused parent, absent and done rows, spawn, join, missing host answer and missing counter."
