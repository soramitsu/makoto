import HostTaskClockHandles

/-! Replay both immediate orders from the actual issued task table.
    Check movement of the task reply and preservation of the two
    shared handles, including short and malformed worker controls. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo parent conversion " ++ msg))

private def checkPool (r : Mutex.Table) : IO Unit := do
  let some (.live 10 parent) := r.tasks.read 1 | bad "absent listener"
  let some (.live 14 worker) := r.tasks.read 2 | bad "absent worker"
  unless r.tasks.next == 3 && r.cells.next == 3 do bad "fresh identifiers"
  let some ⟨.mutex,2,_⟩ := r.cells.read 1 | bad "missing mutex"
  let some ⟨.atomic,3,_⟩ := r.cells.read 2 | bad "missing counter"
  unless parent.ctrl.live.fid == 10 && parent.ctrl.ticks == 64 &&
      worker.ctrl.live.fid == 7 && worker.ctrl.ticks == 1 do bad "control state"
  if (parent.aux 35).isSome || (parent.aux 36).isSome then bad "uncleared temporary"
  let some (.variant 4 0 [.task 2]) := parent.aux 37 | bad "worker result"
  for (u,i,j) in [(parent,12,17),(worker,1,2)] do
    let some (.shared (.mutex 1)) := u.aux i | bad "mutex reference"
    let some (.shared (.atomic 2)) := u.aux j | bad "counter reference"

private def runOrders (p : Schema.Program) (s : Clock.Setup) (worker : Raw.Budget)
    (n : Nat) : IO Unit := do
  let m := Clock.checkedMachine p (Entry.recap Clock.packet n) worker
  let some (.running r) := execute m (.running s.before) [(1,true)] | bad "missing spawn"
  for order in [[(1,false),(2,false)],[(2,false),(1,false)]] do
    let some (.running t) := execute m (.running r) order | bad "failed first turn"
    checkPool t

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,s,x) := Clock.delivery bs Clock.packet root.budget | bad "checked offer"
  for b in [root.budget,⟨1,3⟩,⟨2,2⟩,⟨32,4⟩] do
    let some _ := Clock.prepareDelivery p Clock.packet s b | bad "missing worker"
    runOrders p s b 64
    runOrders p s b 128
  for b in [⟨0,3⟩,⟨1,1⟩] do
    if (Clock.prepareDelivery p Clock.packet s b).isSome then bad "underfunded worker"
  for i in [1,2] do
    let broken := {x.child with aux := setSlot x.child.aux i none}
    if (Rounds.provision p root.budget broken).isSome then bad "missing child handle"
  for reply in [some 1,some 3] do
    if (Relay.Entry.Socket.convert p (Mutex.Accept.back x.issued reply)).isSome then
      bad "wrong task id"
  if (Relay.Entry.Socket.convert p x.issued).isSome then bad "no task reply"
  for n in [62,63] do
    let m := Clock.checkedMachine p (Entry.recap Clock.packet n) root.budget
    let some (.fault .limit) := execute m (.running (x.fork s)) [(2,false),(1,false)]
      | bad "short parent after worker entry"
  IO.println ("Echo conversion matched 16 order and budget combinations and 2 short parents. " ++
    "Rejected 2 short workers, 2 missing handles and 3 malformed task replies.")
