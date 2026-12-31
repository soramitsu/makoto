import HostGrantedTrackRelease

/-! Exercise concrete tracking without replacing the observation
    function or resetting the scheduler's allocation cursor. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root inputsAt emptyObs)
open Entry.Dispatch.Rules.Levels.Coverage
open Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.Handles
open Raw.Full.SharedHeap.Schedule Raw.Full.SharedHeap.Schedule.Lifetime
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)
private def observer : Machine.Obs := fun _ _ => [17,23]

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := Transcript.echo bs | bad "decode"
  let input := {root with budget := ⟨30,3⟩,next := 23}
  let tape := Observation.tape observer (inputsAt 1)
  let req := HostReserve.VC.actual input (fun i => i == 23) tape
  let pick := fun (_ : HostReserve.VC.Input) i => i == 1
  let .handoff w := Entry.Dispatch.start p req | bad "handoff"
  unless w.ctrl.ticks == 28 && w.data.next == 23 do bad "initial cursor"
  unless (Metered.inspect p pick 57 19 req w).isSome do bad "publication"
  let m := Metered.current p pick 57 19 Raw.EchoBudget.worker req
  let f := Metered.initialOf req
  let o := Metered.answers (Metered.relativeRequest req) (Metered.renew pick req) (f w)
  let book := Metered.Direct.booked f
  let wrong := Metered.Direct.booked (obs := observer) (Observation.node emptyObs)
  let mut t := Metered.Direct.boot w
  let mut s := Projected.Grant.fresh 2
  let mut diverged := false
  let hire := [(1,true),(1,false),(1,false)]
  let ds := List.replicate 7 (1,false) ++ hire ++ hire ++
    List.replicate 3 (3,false) ++ List.replicate 3 (2,false)
  for turn in ds do
    let some (.running u) := execute m (.running t) [turn] | bad "step"
    let some y := Sweep.applyAll o s (book.changes t u) | bad "missed update"
    unless Payload.Inventory.balanced book.view book.read u y.refs do bad "reference counts"
    if !diverged then
      match Sweep.applyAll o s (wrong.changes t u) with
      | none => diverged := true
      | some z => diverged := !(Payload.Inventory.balanced wrong.view wrong.read u z.refs)
    t := u
    s := y
  unless diverged && t.tasks.next == 4 && s.data.next == 2 && s.refs.length == 2 do
    bad "shift or retirement"
  let some endState := Sweep.run s s.roots.reverse | bad "sweep"
  unless endState.roots.isEmpty && endState.cells.isEmpty do bad "remaining cells"
  if (Sweep.run s (s.roots ++ s.roots)).isSome then bad "repeated sweep"
  IO.println "Echo concrete ledger covered 19 turns at cursor 23 with split funding. Retired two workers out of order and rejected missing cursor normalization and repeated releases."
