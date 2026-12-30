import HostMixedCertificate
import HostTaskCoverageLimit

/-! Replay both sides of a successful constructor setup. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant request)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo setup " ++ msg))

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Entry.inspect bs | bad "constructor review"
  unless p.package == "echo" && Coverage.Transcript.entryShape p &&
      Coverage.Transcript.Startup.check p do bad "startup review"
  for i in [24,34,23,33] do
    let some f := p.fns[i]? | bad "constructor slot"
    if Constructor.Echo.check {p with fns := p.fns.set i {f with intrinsic := none}} s then
      bad s!"changed slot {i}"
  let rest := Mutex.Accept.Race.system p request.tape grant
  let run := Constructor.Echo.run p grant rest
  for yes in [false,true] do
    let turns := [(1,false),(1,yes),(1,false)]
    let some (.running table) := Coverage.execute run (.running (s.finished grant)) turns | bad "moves"
    let some (.live 10 q) := table.tasks.read 1 | bad "parent"
    unless q.ctrl.ticks == root.budget.steps && (table.tasks.read 2).isSome == yes do bad "race"
    let .fault .limit := run.dispatch q | bad "limit"
  IO.println "Echo checked mutex and atomic setup, refused 4 constructor changes, witnessed limits on both 3-selection suffixes."
