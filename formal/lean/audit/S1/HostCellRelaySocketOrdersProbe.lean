import HostCellRelaySocketOrders

/-! Select both outcomes of the actual spawn and both orders of
    the call and conversion. Mutate the old descriptor, auxiliary
    handles and task number independently. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Constructor.Entry.Transcript (later)
open Relay.Entry.Socket (decidePath branches system)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo socket orders " ++ msg))

private def stream (socket : Int) : Race.Tape := fun i a =>
  if i == 0 then inputsAt socket 3 a
  else
    let r : Host.Reply := ⟨0,List.replicate 4096 10⟩
    if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs a.call a.initial

private def pick (m : Mutex.Machine) (a : Mutex.Table) (i : Nat) (choice : Bool) :
    IO Mutex.Table := do
  let some u := Tasks.Selection.select m a i {grant := choice} | bad s!"missing turn {i}"
  return u

private def changed (q : Mutex.Start) (x : Int) : Mutex.Start :=
  {q with data.host.calls.live.store.locals := (store q).locals.set 26 (number x .I64)}

private def refused (m : Mutex.Machine) (q : Mutex.Start) : IO Unit := do
  let .fault .invalid := m.dispatch q | bad "altered state accepted"

private def cutoff (m : Mutex.Machine) (a : Mutex.Table) : IO Unit := do
  let some (.live 10 parent) := a.tasks.read 1 | bad "lost parent"
  unless parent.ctrl.ticks == 64 do bad "wrong conversion cost"
  let .fault .limit := m.dispatch parent | bad "missing parent limit"

private def trial (p : Schema.Program) (f : Schema.Func) (s : Mutex.Chain) (x : Int) : IO Unit := do
  let q := later (s.success grant) (stream x)
  let some (_,u,.grant hit z) := decidePath p f q | bad "scan"
  unless hit == x && (branches p z).isSome do bad "post check"
  let m := system p grant root.budget
  let a := incoming s grant u
  refused m (changed u (x+1))
  let no ← pick m a 1 false
  if (no.tasks.read 2).isSome then bad "denied task exists"
  cutoff m (← pick m no 1 false)
  let yes ← pick m a 1 true
  let some (.live 10 parent) := yes.tasks.read 1 | bad "parent reply"
  let some (.live 14 child) := yes.tasks.read 2 | bad "missing child"
  unless (store child).locals[0]? == some (number x .I64) do bad "child descriptor"
  refused m (changed parent (x+1))
  refused m {parent with aux := setSlot parent.aux 35 (some (HostSpawn.answer (some 3)))}
  refused m {child with aux := setSlot child.aux 2 (child.aux 1)}
  for first in [1,2] do
    let mid ← pick m yes first true
    let both ← pick m mid (3-first) true
    cutoff m both
    let some (.live 14 w) := both.tasks.read 2 | bad "missing worker"
    unless w.ctrl.live.fid == 7 && w.ctrl.ticks == 1 &&
      (store w).locals[0]? == some (number x .I64) do bad "service call"
    let done ← pick m (← pick m both 2 false) 2 false
    let some (.done 14 v) := done.tasks.read 2 | bad "missing return"
    unless v == Raw.Full.unit do bad "worker value"

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "input"
  let some (s,_,_,_,_) := Mutex.Accept.inspect p | bad "entry"
  let some (f,_) := EchoParent.Launch.inspect p | bad "launcher"
  for x in [1,2,77,9223372036854775807] do trial p f s x
  IO.println "Echo socket orders checked 4 denials, 8 worker returns, 12 parent limits and 16 altered frames."
