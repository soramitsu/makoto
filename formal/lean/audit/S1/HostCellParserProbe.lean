import HostCellParserProgram

/-! Replay the reviewed scheduler to a live worker in both orders.
    At that local boundary use admitted positive tapes, distinguishing
    bytes visible through the loan from bytes beyond the read count. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo parser " ++ msg))

private def step (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m r i {grant := true} | failTest s!"stalled task {i}"
  return u

private def thread (r : Mutex.Table) : IO Mutex.Start := do
  let some (.live 14 q) := r.tasks.read 2 | failTest "lost worker"
  return q

private def payload (n : Nat) : Host.Bytes :=
  List.replicate (n-1) 70 ++ [10] ++ List.replicate (4096-n) 90

private def input (n lf : Nat) : HostLive.Machine.Tape emptyObs := fun i a =>
  let r : Host.Reply := match i with
    | 0 => ⟨n,payload lf⟩
    | 1 => ⟨-2,List.replicate 4096 0⟩
    | _ => ⟨-1,List.replicate 4096 0⟩
  if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs a.call a.initial

private def trial (p : Schema.Program) (a : Mutex.Table) (n lf expectedTick : Nat) : IO Unit := do
  let m := Parser.machine p
  let w := Positive.withTape (← thread a) (input n lf)
  unless (WorkerTurn.first w).status == n do failTest "inadmissible input"
  let u ← step m (a.resume 2 14 w) 2
  let q ← thread u
  let some result := Positive.advanceFrame p q | failTest "missing parser entry"
  let now := result.active
  let some f := p.fns[20]? | failTest "slot"
  unless (Parser.run p f 1 now.ctrl now.data.host).isNone do failTest "short interpreter fuel"
  let blank := {now.ctrl with live := {now.ctrl.live with stack := []}}
  unless (Parser.run p f (Raw.rank root.budget blank + 1) blank now.data.host).isNone do failTest "empty control"
  let some r := Parser.execute p result | failTest "interpreter failure"
  match r with
  | .limit c mem =>
    unless expectedTick == 64 && c.ticks == expectedTick && spent Raw.machine root.budget c &&
        c.saved.length == 2 && c.live.fid == 20 && mem.calls.live.fid == 20 &&
        mem.calls.saved.length == 2 && mem.calls.room == 0 &&
        mem.world.history.length == w.data.host.world.history.length + 1 &&
        (mem.tape 0 WorkerTurn.dataSite).val.status == -2 do failTest "early or displaced cutoff"
    let .fault .limit := m.dispatch q | failTest "lost budget fault"
    unless (Tasks.Selection.select m u 2 {}).isNone do failTest "continued after limit"
  | .returned c _ =>
    let v ← thread (← step m u 2)
    let expected := if lf ≤ n then lf else 0
    let .block ⟨_,2⟩ :: .loop loop .body false :: _ := v.ctrl.live.stack | failTest "caller cursor"
    let [⟨14,_,false,false⟩] := v.ctrl.saved | failTest "caller control"
    let [⟨14,_,[],[],none⟩] := v.data.host.calls.saved | failTest "caller activation"
    let some (.shared (.mutex 1)) := v.aux 1 | failTest "lost mutex"
    let some (.shared (.atomic 2)) := v.aux 2 | failTest "lost atomic"
    unless expectedTick < 64 && c.ticks == expectedTick && v.ctrl.ticks == expectedTick &&
        v.ctrl.live.fid == 7 && loop.site == 22 && v.data.host.calls.live.fid == 7 &&
        v.data.host.calls.room == 1 && (store v).locals[22]? == some (number expected .Usize) &&
        Parser.length w == expected && (store v).locals[1]? == some Full.empty &&
        (store v).locals[2]? == some Full.empty && (WorkerTurn.first v).status == -2 &&
        v.data.host.world.history.length == w.data.host.world.history.length + 1 do
      failTest s!"wrong worker, tick, tape or length for {n} and LF {lf}"

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Decision.inspect bs | failTest "reviewed input"
  unless Parser.check p && EchoFrameInput.verified bs do failTest "frame verification"
  let m := Parser.machine p
  let mut a := s.firstPool
  for _ in [:8] do a ← step m a 1
  let left ← step m a 2
  let right ← step m (← step m a 1) 2
  for r in [left,right] do
    for (n,lf,tick) in [(1,1,41),(1,2,50),(2,2,54),(2,3,63),(3,3,64),
        (3,4,64),(4096,1,41),(4096,2,54),(4096,4096,64)] do
      trial p r n lf tick
  IO.println "Echo parser: 12 returns at ticks 41,50,54,63 and 6 cutoffs at 64 in both orders."
  IO.println "Echo parser: 36 short fuel or empty control runs rejected. No extra host reply consumed."
