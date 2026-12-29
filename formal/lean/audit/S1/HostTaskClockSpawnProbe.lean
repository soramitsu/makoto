import HostTaskClockSpawn

/-! Reuse the checked listener setup for all clocks. Compare actual
    offered and selected launches, including failure, refusal, a fresh
    worker, reply conversion and a later listener iteration. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo spawn clock " ++ msg))

private def verifyReply (k : Option Tasks.TaskId → Mutex.Start) (stop : Nat) : IO Unit := do
  for reply in [none,some 2,some 3,some 63,some 18446744073709551615] do
    unless (k reply).ctrl.ticks == stop && (k reply).ctrl.live.fid == 10 do
      bad "reply changed parent clock"
    match (k reply).aux 35,reply with
    | some (.optional none),none => pure ()
    | some (.optional (some (.task got))),some id => unless got == id do bad "task id"
    | _,_ => bad "wrong reply slot"

private def checkFirst (p : Schema.Program) (s : Clock.Setup) (n : Nat) : IO Unit := do
  let a := Entry.recap Clock.packet n
  let m := Clock.checkedMachine p a root.budget
  let before := s.table.resume 1 10 s.launch
  let old := (Rounds.workerTail p a root.budget).dispatch s.launch
  let .spawn 14 _ previous := old | bad "missing original offer"
  verifyReply previous 62
  match Clock.classify p a.budget s.launch old with
  | .exhausted => unless n == 57 do bad "expired"
  | .overrun stop => unless 57 < n && n < 62 && stop == 62 do bad "wrong overrun"
  | .proceed (.spawn 14 _ k) =>
    unless 62 ≤ n do bad "unpaid worker"
    verifyReply k 62
  | _ => bad "different offer"
  for yes in [true,false] do
    let selected := execute m (.running before) [(1,yes)]
    if n < 62 then
      let some (.fault .limit) := selected | bad "short launch"
    else
      let some (.running r) := selected | bad "missing launch"
      let some (.live 10 v) := r.tasks.read 1 | bad "lost parent"
      unless v.ctrl.ticks == 62 do bad "parent clock"
      if yes then
        let some (.live 14 c) := r.tasks.read before.tasks.next | bad "worker not published"
        unless c.ctrl.ticks == 0 && r.tasks.next == before.tasks.next+1 do bad "fresh worker"
      else
        if (r.tasks.read before.tasks.next).isSome || r.tasks.next != before.tasks.next then
          bad "worker after refusal"
      match m.dispatch v with
      | .fault .limit => unless n < 64 do bad "spurious limit"
      | .next t => unless n ≥ 64 && t.ctrl.ticks == 64 do bad "reply conversion"
      | _ => bad "missing reply conversion"

private def repeated (p : Schema.Program) (s : Clock.Setup) (n : Nat) : IO Unit := do
  let a := Entry.recap Clock.packet n
  let m := Clock.checkedMachine p a root.budget
  let before := s.table.resume 1 10 s.launch
  let some (.running r) := execute m (.running before) [(1,true),(1,false),(1,false)]
    | bad "no second cycle"
  let some (.live 10 u) := r.tasks.read 1 | bad "lost listener"
  unless u.ctrl.ticks == 79 && r.tasks.next == 3 do bad "second issue"
  if n < 84 then
    let .fault .limit := m.dispatch u | bad "second short launch"
  else
    let .spawn 14 _ k := m.dispatch u | bad "second launch"
    verifyReply k 84
    let some (.running after) := execute m (.running r) [(1,true)] | bad "worker 3"
    let some (.live 14 _) := after.tasks.read 3 | bad "absent worker 3"
    let some (.live 10 v) := after.tasks.read 1 | bad "absent parent"
    let some (.optional (some (.task 3))) := v.aux 35 | bad "fresh task name"
    unless v.ctrl.ticks == 84 do bad "second parent clock"

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,s) := Clock.setup bs Clock.packet | bad "constructor setup"
  for n in [57,58,59,60,61,62,63,64] do checkFirst p s n
  for n in [83,84] do repeated p s n
  IO.println ("Echo rejected 1 spent and 4 overlong initial offers on both choices. " ++
    "Checked 3 paid launches, both reply paths, 5 reply values and 2 repeated launch clocks.")
