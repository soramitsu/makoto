import HostCellRelayOrigin

/-! Traverse the staged execution from the Core entry. Selecting task
    2 must fail until the fork, and after any denial. Exercise a
    different startup tape and two worker replies in either order. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant)
open Mutex.Accept
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo staged closure " ++ msg))

private def startup : Machine.Tape emptyObs := fun n site =>
  if n < 2 ∧ site.call.op = .listen then inputsAt 55 3 site else inputsAt 1 n site

private def worker (n : Int) : Race.Tape := fun i a =>
  let reply : Host.Reply := if i == 0 then ⟨n,List.replicate 4096 10⟩ else ⟨0,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial reply then ⟨reply,ok⟩
  else Host.fallback emptyObs a.call a.initial

private def alone (sys : Mutex.Machine) (a : Mutex.Table) : IO Unit := do
  if a.tasks.next != 2 || (a.tasks.read 2).isSome then bad "early worker"
  for yes in [false,true] do
    if (Tasks.Selection.select sys a 2 {grant := yes}).isSome then bad "absent worker ran"

private def step (sys : Mutex.Machine) (a : Mutex.Table) (i : Nat) (yes := true) :
    IO Mutex.Table := do
  let some r := Tasks.Selection.select sys a i {grant := yes} | bad s!"blocked {i}"
  return r

private def runFork (sys : Mutex.Machine) (a : Mutex.Table) (n : Int) : IO Unit := do
  let no ← step sys a 1 false
  alone sys no
  let noJob ← step sys no 1
  alone sys noJob
  let some (.live 10 wait) := noJob.tasks.read 1 | bad "denied parent"
  let .fault .limit := sys.dispatch wait | bad "denial cutoff"
  let yes ← step sys a 1
  let some (.live 14 child) := yes.tasks.read 2 | bad "turn 40"
  unless child.ctrl.live.fid == 14 && child.ctrl.ticks == 0 do bad "closure entry"
  let owners := Mutex.Accept.Owners.view id
  for parentFirst in [false,true] do
    let table ← if parentFirst then step sys yes 1 else pure yes
    let first ← step sys table 2
    let some (.live 14 w) := first.tasks.read 2 | bad "turn 41 or 42"
    unless w.ctrl.live.fid == 7 && w.ctrl.ticks == 1 &&
        owners.count first.tasks 1 == 2 && owners.count first.tasks 2 == 2 do bad "service entry"
    let both ← if parentFirst then pure first else step sys first 1
    let some (.live 10 tail) := both.tasks.read 1 | bad "missing parent"
    let .fault .limit := sys.dispatch tail | bad "parent cutoff"
    let next ← step sys both 2
    let some (.live 14 q) := next.tasks.read 2 | bad "service continuation"
    if n ≤ 0 then
      let .ret v := sys.dispatch q | bad "missing return"
      let done ← step sys next 2
      unless v == Full.unit && owners.count done.tasks 1 == 1 &&
        owners.count done.tasks 2 == 1 do bad "worker release"
    else
      let .fault .limit := sys.dispatch q | bad "worker cutoff"

private def staged (p : Schema.Program) (o : Heap.Oracle) (replies : Race.Tape) (n : Int) :
    IO Unit := do
  let req := Entry.Transcript.input o replies
  let some f := p.fns[10]? | bad "function"
  let some c := Raw.beginAt Raw.machine p 10 | bad "initial control"
  let some t := Calls.prepare p f [] | bad "arguments"
  let mut phase := Entry.origin req f c t
  for _ in [:32] do
    let .core (k+1) z u := phase | bad "early switch"
    phase := Entry.liftHop req k (Entry.one p f req z u)
  let .jobs (.running initialPool) := phase | bad "late switch"
  let sys := Race.system p (worker n) o
  let setup := Constructor.Echo.run p o {sys with dispatch := fun _ => .fault .invalid}
  let mut table := initialPool
  for i in [:6] do
    alone setup table
    let some (.live 10 q) := table.tasks.read 1 | bad "missing caller"
    if !o 0 && i == 2 || o 0 && !o 1 && i == 5 then
      let .ret v := setup.dispatch q | bad "allocation denial"
      unless v == number 2 .U8 do bad "denial exit"
      return
    table ← step setup table 1
  alone sys table
  let incoming ← step sys table 1
  alone sys incoming
  runFork sys incoming n

def main (files : List String) : IO Unit := do
  let [file] := files | bad "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,_,x) := Entry.Transcript.inspected bs | bad "transcript"
  let [_,_,(site,_)] := x.log | bad "issued calls"
  unless (startup 0 site).val.status == 55 && (inputsAt 1 0 site).val.status != 55 do
    bad "alternate reply"
  for replies in [inputsAt 1,startup] do
    staged p (fun _ => false) replies 0
    staged p (fun i => i == 0) replies 0
    for n in [0,1] do staged p grant replies n
  IO.println "Echo entry checked 4 allocation denials, 4 declined spawns and 8 service entries at turns 41 and 42."
