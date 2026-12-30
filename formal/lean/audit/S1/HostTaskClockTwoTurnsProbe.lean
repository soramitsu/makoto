import HostTaskClockTwoTurns

/-! Check both full and mixed schedules with the actual worker counter. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo two turns " ++ msg))

private def inspect (r : Mutex.Table) (ticks worker : Nat) (count : Int) : IO Unit := do
  let some (.live 10 q) := r.tasks.read 1 | bad "absent parent"
  let some (.live 14 u) := r.tasks.read 2 | bad "absent worker"
  unless q.ctrl.ticks == ticks && u.ctrl.ticks == worker && r.tasks.next == 3 do
    bad s!"clocks {q.ctrl.ticks} {u.ctrl.ticks} expected {ticks} {worker}"
  unless Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word count) &&
      Tasks.Selection.readCell r 1 .mutex 2 == some (EchoLock.stats 0 0) do bad "cell update"

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,s,z) := Clock.delivery bs Clock.packet root.budget | bad "setup"
  let some _ := Clock.deny p Clock.packet s z | bad "denial"
  let some v := Clock.admitted p z | bad "grant"
  let m := Clock.renew p Clock.packet 57 15 root.budget
  let some cont := Clock.increment m z | bad "first increment"
  let some (.running r) := execute m (.running s.before) [(1,true)] | bad "spawn"
  let ticks := (cont (EchoCounter.word 0)).ctrl.ticks
  for (i,j,a,b,c) in [(1,1,79,0,0),(1,2,64,1,0),(2,1,64,1,0),(2,2,62,ticks,1)] do
    let some (.running t) := execute m (.running r) [(i,false),(j,false)] | bad "scheduler"
    inspect t a b c
    let predicted := if i != j then z.both s else
      if i == 1 then z.twoParent s v else z.twoWorker s cont
    inspect predicted a b c
    if i != j then
      let some (.running endTable) := execute m (.running t) [(2,false)] | bad "mixed count"
      inspect endTable 64 ticks 1
  let some (.running w) := execute m (.running r) [(2,false)] | bad "worker entry"
  let missing := w.replaceCell 2 none
  if (execute m (.running missing) [(2,false)]).isSome then bad "missing counter"
  let short := Clock.renew p Clock.packet 57 14 root.budget
  let some (.fault .limit) := execute short (.running r) [(1,false),(1,false)] | bad "short clock"
  IO.println ("Echo checked 4 two-turn schedules and 2 mixed increments. " ++
    "Rejected a missing counter and preserved the short parent limit.")
