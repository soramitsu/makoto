import HostWorkerRunAll
import HostMixedSchedules

/-! Check both listeners at worker birth, entry and retirement. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open HostReserve.VC.Package.Echo.Parent (root grant)
open Coverage.Transcript.Startup
open Mutex.Accept.Continuous.Duration
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo worker tracker " ++ msg))

private def completed (r : Mutex.Table) (i : Nat) : Bool :=
  match r.tasks.read i with
  | some (.done 14 x) => x == Raw.Full.unit
  | _ => false

private def declarations (p : Schema.Program) : IO Unit := do
  unless layout p && clearEntry p do bad "original code"
  let some f := p.fns[7]? | bad "worker"
  let some l := f.locals[0]? | bad "worker local"
  let some c := p.fns[14]? | bad "closure"
  let some g := p.fns[21]? | bad "atomic"
  let update := fun (n : Nat) (h : Schema.Func) => {p with fns := p.fns.set n h}
  let localType := fun ty => update 7 {f with locals := f.locals.set 0 {l with ty}}
  if layout (update 7 {f with effects := .Alloc :: f.effects}) ||
      layout (localType (.Mutex l.ty)) || layout (localType (.Atomic l.ty)) ||
      layout (update 21 {g with body := some []}) || clearEntry (update 14 {c with body := none}) then
    bad "missed mutated code"

private def complete (r : Mutex.Table) : Bool :=
  completed r 2 && completed r 3 && r.tasks.next == 4 &&
    Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word 2)

def main (paths : List String) : IO Unit := do
  let [path] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile path).data.toList
  let a := Offset.packet (fun _ => grant) 64 Growth.input.tape
  let b := root.budget
  let moves := [(1,true),(2,false),(2,false)] ++ List.replicate 3 (1,true) ++
    [(3,false),(3,false),(2,false),(3,false)]
  let some (p,s,t) := checkedRun bs a 83 32 b 38 grant moves | bad "tracker"
  declarations p
  let m := configured p a 3 83 32 b 38 grant
  let some u := schedule p b m moves s.before | bad "variable listener"
  unless complete t && complete u do bad "lost a worker"
  let some afterDenial := schedule p b m [(1,false)] s.before | bad "denial"
  unless afterDenial.tasks.next == 2 && (afterDenial.tasks.read 2).isNone &&
      (schedule p b m [(2,false)] afterDenial).isNone do bad "allocated on denial"
  unless (schedule p b m [(2,false)] u).isNone do bad "reused retired slot"
  for short in ([⟨0,4⟩,⟨100,1⟩] : List Raw.Budget) do
    let old := service p a 83 32 short 38 grant
    let some born := schedule p short old [(1,true)] s.before | bad "birth"
    let some (.live 14 workerStart) := born.tasks.read 2 | bad "fresh slot"
    unless workerStart.ctrl.ticks == 0 && (schedule p short old [(2,false)] born).isNone do
      bad "entered outside budget"
    let .fault .invalid := old.dispatch workerStart | bad "hidden provision fault"
  IO.println ("Echo worker tracker checked two listeners, two sibling retirements, " ++
    "five changed declarations, denial, a retired slot and two refused provisions.")
