import HostTaskEchoFiring

/-! Resume both spawn replies at the original clock cut with
    a larger caller budget. Check the next socket and old worker. -/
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

private def refused (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) : IO Unit := do
  unless (Again.attempt p b q).isNone do bad "unsupported continuation"

private def trial (p : Schema.Program) : IO Unit := do
  let some (s,_,_,_,_) := Mutex.Accept.inspect p | bad "entry"
  let some (f,_) := EchoParent.Launch.inspect p | bad "launcher"
  let some (_,u,.grant 77 _) := decidePath p f (later (s.success grant) stream) | bad "scan"
  let b := {root.budget with steps := 83}
  let m := Again.system p grant b root.budget
  let a := incoming s grant u
  for choice in [false,true] do
    let ready ← pick m a 1 choice
    let stop ← pick m ready 1 false
    let some (.live 10 parent) := stop.tasks.read 1 | bad "missing parent"

    let some (j,_) := Again.release p parent | bad "missing conversion"
    unless j == Post.selected choice do bad "wrong reply"
    refused p b {parent with aux := setSlot parent.aux 17 (parent.aux 12)}
    refused p b {parent with aux := setSlot parent.aux 35 (some (.optional none))}
    refused p b {parent with data.host.calls.live.fid := 7}
    refused p b {parent with ctrl.ticks := 65}
    refused p b {parent with ctrl.live.waited := true}
    for i in [26,27] do
      let stale := (store parent).locals.set i (number 42 .I64)
      refused p b {parent with data.host.calls.live.store.locals := stale}
    for i in [43,49] do
      refused p b {parent with aux := setSlot parent.aux i (some (.task 999))}
    refused p {b with steps := if choice then 78 else 68} parent
    if choice then
      refused p b {parent with aux := setSlot parent.aux 37 (some (.variant 4 0 [.task 3]))}
    else
      refused p b {parent with aux := setSlot parent.aux 38 none}
      let high := EchoCounter.word 18446744073709551615
      let wrap ← pick m (stop.replaceCell 2 (some ⟨.atomic,3,high⟩)) 1 true
      let some c := wrap.cells.read 2 | bad "lost cell"
      let some (.live 10 charged) := wrap.tasks.read 1 | bad "lost caller"
      unless c.value == EchoCounter.word 0 && (store charged).locals[42]? == some high do
        bad "old word and wrap"
    let after ← pick m stop 1 true
    unless choice do
      let some (.live 10 charged) := after.tasks.read 1 | bad "missing increment"
      refused p {b with steps := 82} charged
      let stale := (store charged).locals.set 42 Raw.Full.empty
      refused p b {charged with data.host.calls.live.store.locals := stale}
    let resumed ← if choice then pure after else pick m after 1 true
    let some (.live 10 next) := resumed.tasks.read 1 | bad "no next caller"
    unless sharedCopy next do bad "wrong next instruction"
    unless next.ctrl.ticks == (if choice then 79 else 83) do bad "time"
    unless next.data.host.world.history.length == (if choice then 5 else 6) do bad "history"
    let some (Raw.Full.Value.node (.number x .I64) []) := (store next).locals[27]? | bad "descriptor"
    unless x == (if choice then 88 else 99) do bad "next descriptor"
    let some cell := resumed.cells.read 2 | bad "counter"
    unless cell.value == number (if choice then 0 else 1) .U64 do bad "counter update"
    unless (resumed.tasks.read 2).isSome == choice do bad "worker presence"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "expected one Echo input"
  let some p := EchoLock.decode (← IO.FS.readBinFile file).data.toList | bad "decode"
  unless p.package == "echo" do bad "package"
  trial p
  IO.println "Echo resumed 2 parents, checked 2 counter values and refused 24 stale or short continuations."
