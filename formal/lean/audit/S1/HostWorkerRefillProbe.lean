import HostWorkerRefillReplay
import HostTaskRoundWorkerCut

/-! Replay three receives and three successful sends with the same
    caller. Check the exact lock thresholds, callback effects, final
    counter and retirement, plus malformed lock and budget controls. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Listener
open Mutex.Accept.Continuous
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo interval " ++ msg))

private def echo (count : Nat) : Machine.Tape emptyObs := fun i site =>
  if site.call.op == .recv && i < 4 + 2*count then Rounds.oneByte 4 site
  else if site.call.op == .send then
    let r : Host.Reply := ⟨1,[]⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let picks := List.replicate 7 (1,false) ++ [(1,true)]
  let a := HostReserve.VC.actual (budgets root 32 29) grant (echo 3)
  let b : Raw.Budget := ⟨106,4⟩
  let some (p,_,big,r) := Refill.retry bs a 57 20 b picks 234 | bad "new allowance"
  unless big.steps == 348 && big.depth == 4 do bad "total budget"
  let m := Configured.activeAt p a 57 20 big
  let [_,first,second,third,last,counted,doneTask] :=
    Segments.tables p big m (Segments.room big r) r | bad "worker interval"
  for (t,atTime,fee,bytes) in [(first,1,114,0),(second,111,221,1),(third,218,328,2)] do
    let some (.live 14 w) := t.tasks.read 2 | bad "worker"
    unless w.ctrl.ticks == atTime &&
        Tasks.Selection.readCell t 1 .mutex 2 == some (EchoLock.stats bytes bytes) do bad "record"
    let low : Raw.Budget := ⟨fee-1,4⟩
    let high : Raw.Budget := ⟨fee,4⟩
    let poor := Configured.activeAt p a 57 20 low
    unless Refill.quote p low poor t 2 == some fee &&
        (Refill.quote p high (Configured.activeAt p a 57 20 high) t 2).isNone do bad "boundary"
  let some (.live 14 w) := last.tasks.read 2 | bad "last worker"
  let some (.live 14 v) := counted.tasks.read 2 | bad "counter"
  let some (.done 14 x) := doneTask.tasks.read 2 | bad "finish"
  let low : Raw.Budget := ⟨347,4⟩
  unless w.ctrl.ticks == 325 && v.ctrl.ticks == 341 && x == Raw.Full.unit &&
      Tasks.Selection.readCell doneTask 1 .mutex 2 == some (EchoLock.stats 3 3) &&
      Tasks.Selection.readCell doneTask 2 .atomic 3 == some (EchoCounter.word 1) &&
      (Segments.choices p low (Configured.activeAt p a 57 20 low) counted).isEmpty do
    bad "completion"
  let base := Configured.activeAt p a 57 20 b
  for cell in [none,some ⟨.atomic,2,EchoLock.stats 0 0⟩,some ⟨.mutex,2,EchoLock.stats 0 1⟩] do
    if (Refill.quote p b base (first.replaceCell 1 cell) 2).isSome then bad "invalid lock"
  IO.println "Echo replayed three successful sends through lock thresholds 114, 221 and 328, checked retirement at 348 and refused three invalid mutex requests."
