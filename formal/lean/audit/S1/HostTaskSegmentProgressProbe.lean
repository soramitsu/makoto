import HostTaskSegmentFailure
import HostTaskRoundWorkerCut

/-! Distinguish an idle table, a failed callback and a dispatch
    fault. The real launches use admitted tapes and immutable worker
    budgets. Registry mutations are separate controls. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Listener
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo interval " ++ msg))

private def echo : Machine.Tape emptyObs := fun i site =>
  if site.call.op == .recv then Rounds.oneByte 4 site
  else if site.call.op == .send then
    let r : Host.Reply := ⟨1,[]⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let picks := List.replicate 7 (1,false) ++ [(1,true)]
  let a := HostReserve.VC.actual (budgets root 32 29) grant Rounds.oneByte
  let b : Raw.Budget := ⟨106,4⟩
  let some (p,_,r) := Configured.replay bs a 57 20 b picks | bad "launch"
  let m := Configured.activeAt p a 57 20 b
  unless Segments.intervalProgress p b m (Segments.room b r) r do bad "one byte"
  let [t] := Segments.choices p b m r | bad "initial worker turn"
  let some (.live 14 w) := t.tasks.read 2 | bad "worker"
  let .withLock 1 2 _ := m.dispatch w | bad "lock"
  let damaged := t.replaceCell 1 (some ⟨.mutex,2,number 0 .U8⟩)
  let some [.running _,.fault .invalid] := Segments.moves p b m damaged | bad "callback"
  let missing := t.replaceCell 1 none
  let some [.running _] := Segments.moves p b m missing | bad "blocked worker"
  let idle := missing.resume 1 10 w
  unless !Segments.enabled p b m idle && Segments.faultFree p b m idle &&
      !Segments.progress p b m idle do bad "idle table"
  for (k,tape,n) in [(105,Rounds.oneByte,3),(106,echo,1),(220,echo,2)] do
    let a := HostReserve.VC.actual (budgets root 32 29) grant tape
    let b : Raw.Budget := ⟨k,4⟩
    let some (p,_,r) := Configured.replay bs a 57 20 b picks | bad "trial"
    let m := Configured.activeAt p a 57 20 b
    unless Segments.intervalProgress p b m (n-1) r &&
        Segments.reports p b m n r .invalid do bad s!"worker budget {k}"
  IO.println "Echo verified progress at 106, three reachable driver faults, a failed lock callback, a blocked worker and an idle table."
