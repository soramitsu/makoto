import HostTaskClockAllocation

/-! Retain the original handoff clock. Only the service gets the
    second deadline. Check that it covers the launch and the task
    publication separately, including both allocation responses. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo provision " ++ msg))

private def review (p : Schema.Program) (n minimum : Nat) : IO Unit := do
  let a := Entry.recap Clock.packet n
  let .handoff q := Entry.Dispatch.start p a | bad "lost handoff"
  let m := machine p a.budget a.oracle (Clock.withService p Clock.packet n minimum root.budget)
  let budget := max n minimum
  let some last := execute m (Tasks.initial 10 q) (List.replicate 7 (1,false))
    | bad "missing constructor step"
  if budget < 57 then
    let .fault .limit := last | bad "lost pre-launch limit"
    return
  let .running r := last | bad "lost launch"
  let some (.live 10 u) := r.tasks.read 1 | bad "missing parent"
  unless u.ctrl.ticks == 57 && u.data.next == 2 && r.cells.next == 3 &&
      r.tasks.next == 2 && Mutex.Accept.sharedCopy u do bad "changed launch"
  if budget < 62 then
    let .fault .limit := m.dispatch u | bad "spawn exceeds service allowance"
    return
  for yes in [false,true] do
    let some (.running t) := execute m last [(1,yes)] | bad "spawn refusal"
    let some (.live 10 v) := t.tasks.read 1 | bad "missing continuation"
    unless v.ctrl.ticks == 62 && v.ctrl.ticks ≤ budget &&
        t.tasks.next == (if yes then 3 else 2) do bad "post-spawn state"
    if yes then
      let some (.live 14 w) := t.tasks.read 2 | bad "missing worker"
      unless w.ctrl.ticks == 0 do bad "premature worker step"
    else if (t.tasks.read 2).isSome then bad "worker after refusal"

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,_) := Clock.setup bs Clock.packet | bad "setup"
  unless HostReserve.VC.Package.Echo.Entrants.check p do bad "entrants"
  let .ordinary (.rejected .limit ..) := Entry.Dispatch.start p (Entry.recap Clock.packet 28)
    | bad "early handoff"
  for (n,k) in [(29,56),(29,57),(35,61),(29,62),(35,62),(56,62),(62,57)] do
    review p n k
  IO.println ("Echo retained 1 ordinary limit and 3 service limits. Checked 4 paid spawns " ++
    "with both results at tick 62 and no clock reset.")
