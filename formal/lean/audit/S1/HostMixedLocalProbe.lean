import HostMixedLocalResume

/-! Test the two starting states of the local task rules on Echo.
    The program and task table both come from the decoded input. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Answers
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo branch " ++ msg))

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,_) := Clock.setup bs Clock.packet | bad "setup"
  let read := fun low slice => Local.resumeAt bs p Clock.packet low slice root.budget
  for (low,slice) in [(57,14),(83,5)] do
    let some (s,d,y) := read low slice | bad "unrecognized delivery"
    let run := Clock.renew p Clock.packet low slice root.budget
    let first := execute run (.running s.before)
    let some (.running no) := first (List.replicate 4 (1,false)) | bad "denial"
    let some (.live 10 u) := no.tasks.read 1 | bad "denied parent"
    unless u.ctrl.ticks == y.next.ctrl.ticks && u.ctrl.ticks == 83 &&
        u.data.next == 2 && no.tasks.next == 2 && (no.tasks.read 2).isNone &&
        Tasks.Selection.readCell no 2 .atomic 3 == some (EchoCounter.word 1) do bad "denied state"
    for order in [[(2,false),(1,false)],[(1,false),(2,false)]] do
      let some (.running yes) := first ((1,true)::order) | bad "admission"
      let some (.live 10 parent) := yes.tasks.read 1 | bad "admitted parent"
      let some (.live 14 child) := yes.tasks.read 2 | bad "admitted worker"
      unless yes.tasks.next == 3 && parent.ctrl.ticks == d.parent.ctrl.ticks &&
          parent.ctrl.ticks == 64 && child.ctrl.ticks == d.service.ctrl.ticks &&
          child.ctrl.ticks == 1 && child.ctrl.live.fid == 7 &&
          Tasks.Selection.readCell yes 2 .atomic 3 == some (EchoCounter.word 0) do bad "first turns"
    if (first [(2,true)]).isSome || (first [(1,true),(3,false)]).isSome then
      bad "unissued worker"
  for (low,slice) in [(57,13),(82,5),(83,4)] do
    if (read low slice).isSome then bad "accepted insufficient budget"
  IO.println "Checked two denials and four admitted schedules. Refused three short budgets and four unissued selections."
