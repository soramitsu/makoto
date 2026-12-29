import HostCellRelaySocketWorkers

/-! Reuse the actual parent grant and unread tape at service entry.
    Exercise the checked worker schedule to return or refusal. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Constructor.Entry.Transcript (later)
open Worker.Joint.Single (cells)
open Relay.Entry.Socket (decidePath granted)
open Continuous
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo socket worker " ++ msg))

private def stream (socket n : Int) : Race.Tape := fun i a =>
  if i == 0 then inputsAt socket 3 a
  else
    let r : Host.Reply := if i == 1 then ⟨n,List.replicate 4096 10⟩ else ⟨0,[]⟩
    if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs a.call a.initial

private def owners (a : Mutex.Table) (n : Nat) : Bool :=
  let view := Mutex.Accept.Owners.view (fun i => 10 + i)
  view.count a.tasks 11 == n && view.count a.tasks 12 == n

private def choice (p : Schema.Program) (b : Raw.Budget) (v : Mutex.Table) (q : Mutex.Start) :
    Tasks.Selection.Choice Raw.Full.Value := Id.run do
  let some (.lock n) := Continuous.locate p b q | return {}
  let some d := Continuous.inspect p b n q | return {}
  let some old := Tasks.Selection.readCell v d.request.id .mutex 2 | return {}
  let .ok (new,r) := Continuous.pay p (Nested.After.PostCount.allowance b d.node) d.request old
    | return {}
  return {lock := some (fun _ => false,new,r)}

private def trial (p : Schema.Program) (f : Schema.Func) (s : Mutex.Chain)
    (socket n : Int) : IO Unit := do
  let q := later (s.success grant) (stream socket n)
  let some (_,u,.grant x z) := decidePath p f q | bad "scan"
  unless x == socket do bad "descriptor"
  let some (child,w) := Relay.dispatch p f 4 (EchoParent.Launch.versions f)
      (EchoParent.Launch.input f) (cells.cloned x 0) 35 14 EchoParent.captures 7
      (Relay.echo cells x 0) root.budget z | bad "dispatch"
  let a := granted s grant u z child w
  let some (.live 10 parent) := a.tasks.read 1 | bad "parent"
  unless owners a 2 && parent.ctrl.ticks == 62 &&
      (store w).locals[0]? == some (number socket .I64) do bad "handoff"
  for b in [root.budget,⟨106,4⟩,⟨26,4⟩,⟨1,3⟩] do
    let mut v := if b.steps == root.budget.steps then a
      else a.resume 2 14 (beginWorker b w w.data.host.tape)
    let m := Relay.Schedule.mixed p b
    let mut stopped := false
    for j in [:5] do
      let some (.live 14 before) := v.tasks.read 2 | bad "worker"
      unless owners v 2 do bad "missing aliases"
      let next := Rounds.next p b v
      let selected := Tasks.Selection.select m v 2 (choice p b v before)
      match next,selected with
      | some t,some y =>
        match t.tasks.read 2,y.tasks.read 2 with
        | some (.done 14 r),some (.done 14 s) =>
          unless r == Raw.Full.unit && s == r && owners t 1 && owners y 1 &&
              (Rounds.next p b t).isNone do bad "release"
          unless (n == 0 && b.steps ≥ 64 && j == 1) ||
              (n == 1 && b.steps == 106 && j == 2) do bad "unexpected completion"
          stopped := true
          break
        | some (.live 14 r),some (.live 14 s) =>
          unless r.ctrl.ticks == s.ctrl.ticks && r.ctrl.ticks > before.ctrl.ticks &&
              r.ctrl.ticks ≤ b.steps && owners t 2 do bad "ticks"
          v := y
        | _,_ => bad "state mismatch"
      | none,none =>
        let .fault .invalid := m.dispatch before | bad "expected refusal"
        unless (n == 0 && b.steps == 26 && j == 1) ||
            (n == 1 && b.steps ≤ 64 && j == 0) || (b.steps == 1 && j == 0) do
          bad s!"unexpected refusal for {socket}, {n}, {b.steps} at {j}"
        stopped := true
        break
      | _,_ => bad s!"disagreement for {socket}, {n}, {b.steps} at {j}"
    unless stopped do bad "no terminal observation"

def main (args : List String) : IO Unit := do
  let [file] := args | bad "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "input"
  let some (s,_,_,_,_) := Mutex.Accept.inspect p | bad "entry"
  let some (f,_) := EchoParent.Launch.inspect p | bad "launcher"
  for x in [2,77,9223372036854775807] do
    for n in [0,1] do trial p f s x n
  IO.println "Echo service checked 3 alternate sockets, 9 worker releases and 15 live refusals."
