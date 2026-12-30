import HostGrantedFamilySource

/-! A concrete run with multiple detached workers, including
    out-of-order completion. Reject a missing wrapper, a worker
    with the wrong tag, a stale option and an expired task. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Entry.Dispatch.Rules.Levels.Coverage.Projected
open SharedHeap.Schedule.Lifetime
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α := throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let pick := fun (_ : HostReserve.VC.Input) => grant
  let count := 16
  let ids := List.range' 2 count
  let hire := [(1,false)] ++ (List.replicate count [(1,true),(1,false),(1,false)]).flatten
  let some (p,s,busy) := Grant.Family.inspect bs pick 57 19 grant hire | bad "hire"
  let m := Grant.Family.system p pick 57 19 grant
  unless Grant.Family.workers busy == ids.reverse do bad s!"expected workers, got {Grant.Family.workers busy}"
  let some (.live _ q) := busy.tasks.read 1 | bad "parent"
  if Grant.Family.scan (busy.resume 1 10 {q with aux := fun _ => none}) then bad "missing wrappers"
  if Grant.Family.scan (busy.resume 2 10 q) then bad "wrong tag"
  let stale := fun i => if i == 14 then q.aux 17 else q.aux i
  if Grant.Family.scan (busy.resume 1 10 {q with aux := stale}) then bad "stale option"
  let order := ids.filter (fun j => j % 2 == 1) ++ ids.filter (fun j => j % 2 == 0)
  let retire := order.flatMap fun i => List.replicate 3 (i,false)
  let some done := Grant.Family.run m s.first.before (hire ++ retire) | bad "retire"
  unless (Grant.Family.workers done).isEmpty do bad "live worker"
  if (Grant.Family.play m done [(2,false)]).isSome then bad "expired worker"
  if (Grant.Family.play m done [(count+2,false)]).isSome then bad "absent worker"
  IO.println s!"Echo lifetime replay accepted {6+hire.length+retire.length} dispatches, {count} workers retired out of order. Rejected missing wrappers, wrong tag, stale option, expired and absent workers."
