import HostTaskClockChoices

/-! Compare the forced length with actual scheduler selection at each
    change of phase, using the same decoded listener and allocation
    answers. The nonexistent worker may never run on this prefix. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo forced parent " ++ msg))

private def compareAt (p : Schema.Program) (n wanted : Nat) : IO Unit := do
  let a := Entry.recap Clock.packet n
  let .handoff q := Entry.Dispatch.start p a | bad "handoff"
  let m := Clock.checkedMachine p a root.budget
  let count := Clock.selections n
  unless count == wanted do bad s!"wrong count at {n}"
  let mut state := Tasks.initial 10 q
  for i in [:count] do
    let .running r := state | bad s!"early stop at {n}"
    let some (.live 10 u) := r.tasks.read 1 | bad "missing parent"
    unless u.ctrl.ticks ≤ n && r.tasks.next == 2 do bad "out-of-bounds parent"
    if (execute m state [(2,false)]).isSome then bad "phantom selection"
    let some nextState := execute m state [(1,i%2 == 1)] | bad "missing selection"
    state := nextState
  if n < 57 then
    let .fault .limit := state | bad s!"missing limit at {n}"
  else
    let .running r := state | bad "expected launch"
    let some (.live 10 u) := r.tasks.read 1 | bad "missing listener"
    unless u.ctrl.ticks == 57 && Mutex.Accept.sharedCopy u do bad "wrong launch site"

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,_) := Clock.setup bs Clock.packet | bad "setup"
  let .ordinary (.rejected .limit ..) := Entry.Dispatch.start p (Entry.recap Clock.packet 28)
    | bad "ordinary cutoff"
  for (n,count) in [(29,2),(30,3),(32,3),(33,4),(34,5),(35,6),(37,6),(38,7),(56,7),(57,7)] do
    compareAt p n count
  IO.println ("Echo forced prefix matched 1 ordinary limit, 9 scheduler limits and 1 launch. " ++
    "Checked 50 parent selections and rejected 50 premature worker selections.")
