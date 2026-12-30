import HostTaskClockAdmittedBudget

/-! Hold the worker still to measure the first granted parent step.
    Then exercise longer mixed traces including real worker turns. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo repeat " ++ msg))

private def trace (p : Schema.Program) (s : Clock.Setup) (slice : Nat) (grants : List Bool) : IO Unit := do
  let m := Clock.renew p Clock.packet 57 slice root.budget
  let mut r := s.before
  let mut stamp : Cycle.Stamp := ⟨0,0,0⟩
  for grant in grants do
    let some (.live 10 q) := r.tasks.read 1 | bad "parent"
    unless Cycle.atCopy q == some stamp && stamp.fresh == r.tasks.next do bad "stale copy"
    for i in [0:6] do
      let some (.live 10 u) := r.tasks.read 1 | bad "missing parent"
      if i != 0 && Mutex.Accept.sharedCopy u then break
      let some state := execute m (.running r) [(1,i==0 && grant)] | bad "step"
      match state with
      | .running t => r := t
      | _ => bad "terminal"
    stamp := stamp.next grant 0
    let some (.live 10 u) := r.tasks.read 1 | bad "lost parent"
    unless Cycle.atCopy u == some stamp do bad "next clock"
    if grant then
      let id := r.tasks.next-1
      let some (.running t) := execute m (.running r) [(id,false),(id,false)] |
        bad s!"worker {id} {repr stamp}"
      r := t
  unless r.tasks.next == stamp.fresh && stamp.prior == 6 do bad "final table"

private def first (s : Clock.Setup) (m : Mutex.Machine) (paid : Bool) : IO Unit := do
  let some endState := execute m (.running s.before) [(1,true),(1,false),(1,false)]
    | bad "first parent schedule"
  if !paid then
    let .fault .limit := endState | bad "expected limit"
    return
  let .running r := endState | bad "lost listener"
  let some (.live 10 q) := r.tasks.read 1 | bad "parent"
  let some (.live 14 w) := r.tasks.read 2 | bad "worker"
  unless q.ctrl.ticks == 79 && w.ctrl.ticks == 0 && r.tasks.next == 3 &&
      Cycle.atCopy q == some ⟨1,0,0⟩ do bad "post-grant copy"

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,s,z) := Clock.delivery bs Clock.packet root.budget | bad "setup"
  let some v := Clock.admitted p z | bad "grant"
  unless v.ctrl.ticks == 79 do bad "result"
  for n in [64,65,66,78,79,80] do
    first s (Clock.checkedMachine p (Entry.recap Clock.packet n) root.budget) (79 ≤ n)
  for (minimum,slice) in [(57,14),(57,15),(78,14),(79,14),(83,5)] do
    first s (Clock.renew p Clock.packet minimum slice root.budget) (79 ≤ minimum || 15 ≤ slice)
  for n in [15,22] do
    trace p s n [true,false,false,true,true,false]
    trace p s n [false,true,false,false,true,false]
  IO.println ("Echo grants kept 6 limits and reached 5 new copies at tick 79. " ++
    "Checked 24 mixed launches and 10 worker entries with counter updates.")
