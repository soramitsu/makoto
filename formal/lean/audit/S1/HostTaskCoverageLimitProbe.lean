import HostTaskCoverageExcluded

/-! Replay the byte-bound counterexample. In both cases a real
    scheduler selection faults, with no execution after the fault. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root grant)
open Constructor.Entry.Dispatch.Rules.Levels.Coverage
open EchoLimit (fixedInput residual turns)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo mixed coverage " ++ msg))

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "expected one Echo input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLimit.inspect bs | bad "unconfirmed cuts"
  unless (EchoLimit.inspect (bs ++ [0])).isNone do bad "accepted changed bytes"
  let .handoff q := Entry.Dispatch.read bs fixedInput | bad "missing handoff"
  let m := machine p root.budget grant (residual p)
  let start := Tasks.initial 10 q
  unless (execute m start [(2,false)]).isNone do bad "unknown worker"
  for yes in [false,true] do
    let some (.running r) := execute m start (turns yes) | bad "short trace"
    let some (.live 10 v) := r.tasks.read 1 | bad "missing caller"
    unless v.ctrl.ticks == 64 && (r.tasks.read 2).isSome == yes do bad "wrong branch"
    let some (.fault .limit) := execute m (.running r) [(1,false)] | bad "wrong fault"
    unless (execute m (.running r) [(1,false),(1,false)]).isNone do bad "execution after fault"
  IO.println "Echo mixed coverage found both parent faults after 10 selections and refused 4 invalid traces or packets."
