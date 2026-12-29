import HostTaskClockWorkerReport
import HostTaskRoundWorkerCut
import HostMixedSchedules

/-! A one-byte read needs a larger worker even when listener clocks grow. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo worker budget " ++ msg))

open Coverage.Transcript.Startup

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let req := Offset.packet (fun _ => HostReserve.VC.Package.Echo.Parent.grant) 64 Rounds.oneByte
  for worker in [root.budget,⟨106,4⟩] do
    let some (p,s,z) := Clock.delivery bs req worker | bad "delivery"
    let short := worker.steps == 64
    unless Clock.workerSite p z.service && Clock.failedWorker p worker z == short do bad "inspection"
    for (minimum,slice) in [(57,1),(57,4),(57,5),(57,15),(62,1),(83,32),(300,500)] do
      let m := Clock.renew p req minimum slice worker
      if minimum < 62 && slice < 5 then
        let some (.fault .limit) := execute m (.running s.before) [(1,true)] | bad "offer"
        continue
      let some (.running r) := execute m (.running s.before) [(1,true),(2,false)] | bad "grant"
      if short then
        let some (.fault .invalid) := execute m (.running r) [(2,false)] | bad "short worker"
      else
        let .withLock 1 2 _ := m.dispatch z.service | bad "expected callback"
        let some u := Rounds.payWorker p worker m r 2 | bad "payment"
        let some (.live 14 w) := u.tasks.read 2 | bad "missing worker"
        unless w.ctrl.ticks == 94 &&
            Tasks.Selection.readCell u 1 .mutex 2 == some (EchoLock.stats 1 0) do bad "statistics"
        let some (.running done) := execute m (.running u) [(2,false),(2,false)] | bad "end"
        let some (.done 14 v) := done.tasks.read 2 | bad "unfinished worker"
        unless v == Raw.Full.unit && Tasks.Selection.readCell done 2 .atomic 3 ==
            some (EchoCounter.word 1) do bad "return"
    let altered := {z.service with aux := setSlot z.service.aux 1 none}
    if Clock.workerSite p altered then bad "missing handle"
  IO.println ("Echo one-byte request kept 4 listener limits and 5 worker failures. " ++
    "With 106 worker steps all 5 callbacks, increments and returns succeeded.")
