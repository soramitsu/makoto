import HostTaskProgram
import HostCellEntryStreams

/-! Distinguish parent and worker clock cuts from malformed
    frames on the actual decoded descriptor-aware scheduler. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Constructor.Entry.Transcript (later)
open Constructor.Entry.Dispatch.Rules.Levels (observe diagnose)
open Relay.Entry.Socket (decidePath system)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo task limits " ++ msg))

private def stream : Race.Tape := fun i a =>
  if i == 0 then inputsAt 77 3 a
  else
    let r : Host.Reply := ⟨0,List.replicate 4096 10⟩
    if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs a.call a.initial

private def pick (m : Mutex.Machine) (a : Mutex.Table) (i : Nat) (choice : Bool) :
    IO Mutex.Table := do
  let some u := Tasks.Selection.select m a i {grant := choice} | bad s!"missing turn {i}"
  return u

private def invalid (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) : IO Unit := do
  let .action (.fault .invalid) := observe p grant b q | bad "misclassified invalid action"

private def trial (p : Schema.Program) : IO Unit := do
  let some (s,_,_,_,_) := Mutex.Accept.inspect p | bad "entry"
  let some (f,_) := EchoParent.Launch.inspect p | bad "launcher"
  let some g := p.fns[7]? | bad "service"
  let some (_,u,.grant 77 _) := decidePath p f (later (s.success grant) stream) | bad "scan"
  let m := system p grant root.budget
  let a := incoming s grant u
  let altered := (store u).locals.set 26 (number 76 .I64)
  invalid p root.budget {u with data.host.calls.live.store.locals := altered}
  for choice in [false,true] do
    let ready ← pick m a 1 choice
    let stop ← pick m ready 1 false
    let some (.live 10 parent) := stop.tasks.read 1 | bad "missing parent"
    let .parent := observe p grant root.budget parent | bad "parent time"
    unless parent.ctrl.ticks == root.budget.steps &&
      Post.here parent.ctrl.live.stack == some (Post.nextSite (Post.selected choice)) do
      bad "wrong parent location"
  let yes ← pick m a 1 true
  let some (.live 14 child) := yes.tasks.read 2 | bad "missing child"
  invalid p root.budget {child with aux := setSlot child.aux 2 (child.aux 1)}
  let both ← pick m yes 2 true
  let some (.live 14 w) := both.tasks.read 2 | bad "missing worker"
  let tiny := {root.budget with steps := 1}
  invalid p tiny {w with aux := setSlot w.aux 2 (w.aux 1)}
  invalid p tiny {w with ctrl.live.fid := 14}
  invalid p tiny {w with data.host.calls.live.fid := 14}
  invalid p {tiny with depth := 1} w
  invalid p {tiny with steps := 0} w
  let sites : List Nat := [0,1,2,3,3,4,5,6,7,8,10,11,12,13,14,15,50,51,52]
  for site in sites, tick in [1:20] do
    let b := {root.budget with steps := tick}
    let .worker z _ := observe p grant b w | bad s!"worker cut at {tick}"
    unless z.ticks == tick && place Raw.machine z.live.stack == site do bad "worker location"
    let .rejected .limit pos time := drive Raw.machine Continuous.eng p g b
      (Raw.rank b w.ctrl + 1) w.ctrl w.data.host | bad "worker verdict"
    unless pos == site && time == tick+1 do bad "interpreter location"
  let .action (.atomic ..) := observe p grant {root.budget with steps := 20} w |
    bad "counter mislabeled"

open Tasks.Selection.Terminal.Search (closed)
open Constructor (machine)

private def segments (p : Schema.Program) : IO Unit := do
  for i in [:4] do
    let o : Heap.Oracle := fun j => if j == 0 then i % 2 == 1 else decide (i ≥ 2)
    let a := Constructor.Entry.Transcript.input o (inputsAt 1)
    let driver := Mutex.Accept.Race.system p a.tape o
    let rest := Constructor.Echo.choices p {driver with dispatch := fun _ => .fault .invalid}
    let some q := Constructor.Entry.enter p a | bad "no constructor"
    let pool := Tasks.initial (V := Raw.Full.Value) (F := Raw.Full.Fault) a.fid q
    let ask := fun result checkpoint count => Tasks.Selection.Terminal.Search.Renew.segment
      (Constructor.machine p a.budget o rest) closed (· == number result .U8)
      (fun _ => checkpoint) count pool
    if i == 3 then
      unless ask 2 true 64 == some false do bad "accepted fault at checkpoint"
    else
      let n := if o 0 then 6 else 3
      unless ask 2 false n == some true && ask 1 false n == some false do bad "result"
      unless ask 2 false (n-1) == some false && ask 2 true (n-1) == some true do
        bad "checkpoint"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "expected one Echo input"
  let some p := EchoLock.decode (← IO.FS.readBinFile file).data.toList | bad "decode"
  unless p.package == "echo" do bad "package"
  trial p
  IO.println "Echo limits checked 2 parent cuts, 19 worker cuts, 1 counter and 7 invalid cases."
  segments p
  IO.println "Echo segments checked 3 exits, 3 shorter checkpoints, 3 wrong results and 1 fault beyond setup."
