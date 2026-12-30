import HostWorkerReserveSearch
import HostTaskRoundWorkerCut

/-! Three distinct checked deadlines in real decoded Echo workers.
    Preserve a parent failure, a failed callback and malformed worker
    cells as negative controls. -/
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
  for (before,low,cap,send) in [(64,65,106,false),(105,106,106,false),(106,114,134,true)] do
    let tape := if send then echo 1 else Rounds.oneByte
    let a := HostReserve.VC.actual (budgets root 32 29) grant tape
    let b : Raw.Budget := ⟨before,4⟩
    let some (p,_,big,_) := Refill.Automatic.reserve bs a 57 20 b picks cap |
      bad s!"reserve {before}"
    unless big.steps == cap && big.depth == b.depth do bad "budget"
    let some (_,_,r) := Configured.replay bs a 57 20 b picks | bad "original"
    let m := Configured.activeAt p a 57 20 b
    unless Refill.Automatic.survey p b m r == some low &&
        (Refill.Automatic.prices low (low-1)).isEmpty do bad s!"threshold {before}"
    if before == 64 then
      let [t] := Segments.choices p b m r | bad "entry"
      let some (.live 14 w) := t.tasks.read 2 | bad "worker"
      let some (c,_) := diagnose p b w | bad "diagnosis"
      unless c.ticks == 64 && (Raw.step machine p b {} c).status == .abort .steps do
        bad "ordinary deadline"
      let broken := t.replaceCell 2 none
      if (Refill.Automatic.charge p b m broken 2).isSome then bad "lost counter"
      let stalled : Mutex.Machine := {m with dispatch := fun _ => .fault .limit}
      if (Refill.Automatic.charge p b stalled t 1).isSome then bad "parent limit"
      let malformed := t.replaceCell 1 (some ⟨.mutex,2,number 0 .U8⟩)
      if (Refill.Automatic.charge p big (Configured.activeAt p a 57 20 big) malformed 2).isSome
        then bad "callback fault"
  IO.println "Echo recovered a deadline at 64, a short return at 105 and a lock reservation at 106, preserving a parent fault, a callback failure and a missing counter."
