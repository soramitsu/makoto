import HostTaskEchoIssued

/-! Decoded second accepts, including a repeated denial or two
    live workers. Reject stale parent frames, copied task rights,
    swapped scalar inputs and insufficient ticks. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Constructor.Entry.Transcript (later)
open Constructor.Entry.Dispatch.Rules.Levels
open Relay.Entry.Socket (decidePath)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo parent continuation " ++ msg))

private def stream : Race.Tape := fun i a =>
  if i == 0 then inputsAt 77 3 a
  else if i == 1 then inputsAt 88 3 a
  else if i == 2 then inputsAt 99 3 a
  else
    let r : Host.Reply := ⟨0,List.replicate 4096 10⟩
    if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs a.call a.initial

private def pick (m : Mutex.Machine) (a : Mutex.Table) (i : Nat) (choice : Bool) :
    IO Mutex.Table := do
  let some u := Tasks.Selection.select m a i {grant := choice} | bad s!"missing turn {i}"
  return u

private def stale (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) : IO Unit := do
  unless (Again.refork p grant b q).isNone do bad "accepted stale launch"

private def setLocal (q : Mutex.Start) (i : Nat) (v : Raw.Full.Value) :=
  {q with data.host.calls.live.store.locals := (store q).locals.set i v}

private def child (a : Mutex.Table) (i : Nat) (fn : Nat) (x : Int) : IO Unit := do
  let some (.live 14 w) := a.tasks.read i | bad "missing child"
  unless w.ctrl.live.fid == fn && w.data.host.calls.live.fid == fn do bad "wrong child"
  unless (store w).locals[0]? == some (number x .I64) do bad "child socket"
  let some (.shared (.mutex 1)) := w.aux 1 | bad "child mutex"
  let some (.shared (.atomic 2)) := w.aux 2 | bad "child counter"

private def trial (p : Schema.Program) : IO Unit := do
  let some (s,_,_,_,_) := Mutex.Accept.inspect p | bad "entry"
  let some (f,_) := EchoParent.Launch.inspect p | bad "launcher"
  let some (_,u,.grant 77 _) := decidePath p f (later (s.success grant) stream) | bad "scan"
  let b := {root.budget with steps := 88}
  let m := Again.extended p grant b root.budget
  let a := incoming s grant u
  stale p b u
  for choice in [false,true] do
    let ready ← pick m a 1 choice
    let stop ← pick m ready 1 false
    let some (.live 10 parent) := stop.tasks.read 1 | bad "missing parent"

    stale p b parent
    let after ← pick m stop 1 true
    let resumed ← if choice then pure after else pick m after 1 true
    let some (.live 10 next) := resumed.tasks.read 1 | bad "no next caller"
    unless sharedCopy next do bad "wrong next instruction"
    unless next.ctrl.ticks == (if choice then 79 else 83) do bad "time"
    unless next.data.host.world.history.length == (if choice then 5 else 6) do bad "history"
    let some (Raw.Full.Value.node (.number x .I64) []) := (store next).locals[27]? | bad "descriptor"
    unless x == (if choice then 88 else 99) do bad "next descriptor"
    stale p {b with steps := next.ctrl.ticks + 4} next
    stale p b {next with ctrl.ticks := parent.ctrl.ticks}
    stale p b {next with ctrl.live.waited := true}
    stale p b {next with data.host.world.history := parent.data.host.world.history}
    stale p b {next with aux := setSlot next.aux 12 (next.aux 17)}
    stale p b {next with aux := setSlot next.aux 17 none}
    stale p b {next with aux := setSlot next.aux 38 (if choice then some (.record 3 []) else none)}
    for i in [31,35,37,39,49] do
      stale p b {next with aux := setSlot next.aux i (some (.task 2))}
    for i in [26,27] do stale p b (setLocal next i (number 77 .I64))
    for i in [21,22] do stale p b (setLocal next i (number 1 .U64))
    for i in [40,41,42,43] do
      stale p b (setLocal next i (number 101 (if i < 42 then .I64 else .U64)))
    let some (z,_) := Again.refork p grant b next | bad "refork"
    unless z.ctrl.ticks == next.ctrl.ticks + 5 do bad "launch time"
    let id := resumed.tasks.next
    unless id == (if choice then 3 else 2) do bad "wrong fresh index"
    for allow in [false,true] do
      let outcome ← pick m resumed 1 allow
      let some (.live 10 continuedParent) := outcome.tasks.read 1 | bad "caller"
      unless continuedParent.ctrl.ticks == z.ctrl.ticks do bad "caller time"
      stale p b continuedParent
      let .fault .limit := m.dispatch continuedParent | bad "caller advanced without a checked reply"
      if choice then child outcome 2 14 77
      if allow then
        let some (.optional (some (.task j))) := continuedParent.aux 35 | bad "missing handle"
        unless j == id && outcome.tasks.next == id+1 do bad "reused identifier"
        child outcome id 14 x
        let called ← pick m outcome id false
        child called id 7 x
        if choice then child called 2 14 77
      else
        let some (.optional none) := continuedParent.aux 35 | bad "wrong denial"
        unless outcome.tasks.next == id && (outcome.tasks.read id).isNone do bad "invented child"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "expected one Echo input"
  let some p := EchoLock.decode (← IO.FS.readBinFile file).data.toList | bad "decode"
  unless p.package == "echo" do bad "package"
  trial p
  IO.println "Echo checked 4 second spawn outcomes, entered 2 new workers and refused 47 stale or short launches."
