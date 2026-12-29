import HostCellPositiveAction
import HostCellDecisionBytes

/-! Replay the reviewed scheduler to a live worker in both orders.
    At that local boundary use admitted positive tapes, distinguishing
    bytes visible through the loan from bytes beyond the read count. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo positive " ++ msg))

private def step (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m r i {grant := true} | failTest s!"stalled task {i}"
  return u

private def thread (r : Mutex.Table) : IO Mutex.Start := do
  let some (.live 14 q) := r.tasks.read 2 | failTest "lost worker"
  return q

private def payload (n : Nat) : Host.Bytes :=
  List.replicate (n-1) 70 ++ [10] ++ List.replicate (4096-n) 90

private def input (n : Nat) : HostLive.Machine.Tape emptyObs := fun i a =>
  let r : Host.Reply := if i == 0 then ⟨n,payload n⟩ else ⟨-2,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs a.call a.initial

/-- Stop at the parser, never provide a value for its return. -/
private def marker (s : Positive.Suspended) : Mutex.Act :=
  if s.active.ctrl.live.fid == 20 && s.active.ctrl.ticks == 27 &&
      s.active.data.host.calls.live.fid == 20 then .fault .trapped else .fault .invalid

private def trial (p : Schema.Program) (m : Mutex.Machine) (a : Mutex.Table) (n : Nat) : IO Unit := do
  let w := Positive.withTape (← thread a) (input n)
  unless (WorkerTurn.first w).status == n do failTest "inadmissible input"
  let u ← step m (a.resume 2 14 w) 2
  let q ← thread u
  unless q.ctrl.ticks == 22 && q.ctrl.live.fid == 7 && Positive.prepared q do
    failTest "worker before guard"
  let some result := Positive.advanceFrame p q | failTest "missing parser entry"
  let now := result.active
  let [.block ⟨_,0⟩] := now.ctrl.live.stack | failTest "parser stack"
  let [⟨7,.block ⟨_,2⟩ :: .loop inner .body false :: .block ⟨_,16⟩ :: _,false,false⟩,
       ⟨14,[.block ⟨_,1⟩],false,false⟩] := now.ctrl.saved | failTest "caller cursors"
  let [up,prior] := now.data.host.calls.saved | failTest "saved activations"
  let some (.shared (.mutex 1)) := result.saved 1 | failTest "lost lock"
  let some (.shared (.atomic 2)) := result.saved 2 | failTest "lost atomic"
  let expected := EchoParse.input (List.replicate (n-1) 70 ++ [10])
  unless inner.site == 22 && now.ctrl.live.fid == 20 && now.ctrl.ticks == 27 &&
      now.data.host.calls.live.fid == 20 && now.data.host.calls.live.views == [0] &&
      now.data.host.calls.live.dst == some 22 && now.data.host.calls.room == 0 &&
      up.fid == 7 && prior.fid == 14 && (now.aux 1).isNone && (now.aux 2).isNone &&
      up.store.locals[1]? == some Full.empty && up.store.locals[2]? == some Full.empty &&
      (store now).locals[0]? == some expected && (store now).locals[1]? == some (number 4096 .Usize) &&
      Full.view up.store EchoFrameCall.loan true == some expected &&
      now.data.host.world.history.length == w.data.host.world.history.length + 1 do
    failTest s!"wrong caller, loan or parser state for {n}"
  let .fault .trapped := m.dispatch q | failTest "parser continuation was not called"
  for edit in [{q with aux := fun _ => none},{q with ctrl := {q.ctrl with saved := []}},
      {q with ctrl := {q.ctrl with ticks := 21}},{q with aux := setSlot q.aux 7 (q.aux 2)}] do
    let .fault .invalid := m.dispatch edit | failTest "accepted malformed handoff"

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Decision.inspect bs | failTest "reviewed input"
  let m := Positive.host p grant marker
  let mut a := s.firstPool
  for _ in [:8] do a ← step m a 1
  let left ← step m a 2
  let right ← step m (← step m a 1) 2
  for r in [left,right] do
    for n in [1,2,257,4096] do trial p m r n
  IO.println "Echo positive: 8 local reads in 2 orders, loan lengths 1,2,257,4096, parser at tick 27."
  IO.println "Echo positive: 32 malformed handoffs rejected. Parser continuation supplied no result."
