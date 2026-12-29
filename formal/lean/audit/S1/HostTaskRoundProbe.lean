import HostTaskRoundEntry

/-! Derive each pool from the actual released entry and each
    counter from its clock and host history. Preserve every issued
    worker and refuse misstated event counts. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (root grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo rounds " ++ msg))

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := {Growth.input with budget := {root.budget with steps := 300}}
  for choices in [[true,true,false,false,true],[false,false,true,true,false]] do
    let ds := choices.map fun y => (y,0)
    let some (p,t) := Rounds.release bs a ds | bad "schedule"
    let n := (choices.filter id).length
    let some (.live 10 caller) := t.tasks.read 1 | bad "missing parent"
    unless caller.ctrl.ticks == 57+22*5+4*(5-n) &&
        caller.data.host.world.history.length == 4+5+(5-n) &&
        t.tasks.next == 2+n && (t.tasks.read (2+n)).isNone do bad "accounting"
    for i in [2:2+n] do
      let some (.live 14 worker) := t.tasks.read i | bad "missing worker"
      unless worker.ctrl.live.fid == 14 && worker.ctrl.ticks == 0 do bad "ran worker"
    unless (Rounds.series p a [(choices.head!,1)]).isNone do bad "wrong retries"
    unless (Rounds.series p {a with budget := root.budget} ds).isNone do bad "short clock"
    let some firstPool := Rounds.series p a [] | bad "empty schedule"
    let absent := firstPool.replaceCell 2 none
    unless (Rounds.play (Rounds.fullDriver p a) absent ⟨0,0,0⟩ [(false,0)]).isNone do
      bad "missing counter"
  unless (Rounds.release (bs ++ [0]) a []).isNone do bad "trailing bytes"
  IO.println "Echo verified two five-round schedules, 5 live workers and 5 denials. Refused wrong retry counts, short clocks, missing cells and changed bytes."
