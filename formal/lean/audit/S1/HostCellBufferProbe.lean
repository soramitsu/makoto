import HostCellBufferAction

/-! The delimiter falls just outside each received prefix. Check the
    caller cutoff and the exhausted callback depth separately. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo buffer " ++ msg))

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

private def trial (p : Schema.Program) (a : Mutex.Table) (n : Nat) : IO Unit := do
  let m := Buffer.machine p
  let w := Positive.withTape (← thread a) (input n (n+1))
  unless (WorkerTurn.first w).status == n && Parser.length w == 0 do failTest "input"
  let u ← step m (a.resume 2 14 w) 2
  let q ← thread u
  let some s := Positive.advanceFrame p q | failTest "parser entry"
  let some r := Parser.execute p s | failTest "parser failure"
  unless (Tasks.Selection.select m u 2 {}).isNone do failTest "unexpected task progress"
  match r with
  | .limit c _ =>
    unless n ≥ 3 && c.ticks == 64 do failTest "unexpected parser cutoff"
    let .fault .limit := m.dispatch q | failTest "parser fault"
  | .returned c mem =>
    let v := Parser.restore s c mem
    let some next := Buffer.run p 4 c mem | failTest "worker arm"
    match next with
    | .cutoff last atEnd =>
      unless n == 2 && c.ticks == 63 && last.ticks == 64 && spent Raw.machine root.budget last &&
          Raw.Full.place Raw.machine last.live.stack == 27 &&
          atEnd.calls.live.store.locals[23]? == some (number 0 .Usize) &&
          (atEnd.tape 0 WorkerTurn.dataSite).val.status == -2 do failTest "worker cutoff"
      let .fault .limit := m.dispatch q | failTest "worker fault"
    | .done last atLock =>
      let x := Buffer.update v last atLock
      let .withLock 1 2 _ := m.dispatch q | failTest "lost mutex request"
      let .block win :: _ := last.live.stack | failTest "lock cursor"
      let some pair := Raw.machine.fetch win | failTest "missing lock"
      let some req := EchoLock.capture p pair.1 (Buffer.handles x) | failTest "missing counts"
      let some old := Tasks.Selection.readCell u 1 .mutex 2 | failTest "missing statistics"
      let b := Buffer.residual last
      unless n == 1 && c.ticks == 50 && last.ticks == 54 && pair.1.site == 47 &&
          req.id == 1 && req.got == number 1 .U64 && req.put == number 0 .U64 &&
          old == EchoLock.stats 0 0 && b.depth == 1 && b.steps == 9 &&
          (WorkerTurn.first x).status == -2 do failTest "lock capture"
      let first := Raw.step Raw.machine p root.budget {} last
      let .running := first.status | failTest "callback entry"
      unless first.state.live.fid == 13 && first.state.saved.length == 2 && first.state.ticks == 55 do
        failTest "callback stack"
      let .abort .depth := (Raw.step Raw.machine p root.budget {} first.state).status
        | failTest "recorder depth"
      let .rejected .limit 0 1 := Calls.enter p 13 (EchoLock.arguments req old) b (Buffer.fuel b)
        | failTest "callback limit"
      let .error .limit := Buffer.callback p b req old | failTest "published through fault"
      let .fault .invalid := Buffer.lock p {x with aux := fun _ => none}
        | failTest "accepted absent mutex"
      let .error .invalid := Buffer.callback p b {req with got := Full.empty} old
        | failTest "accepted empty received count"
      let .error .invalid := Buffer.callback p b req Full.empty | failTest "accepted missing referent"

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Decision.inspect bs | failTest "reviewed input"
  unless Buffer.check p && Parser.check p && EchoFrameInput.verified bs do failTest "program checks"
  let m := Buffer.machine p
  let mut a := s.firstPool
  for _ in [:8] do a ← step m a 1
  let left ← step m a 2
  let right ← step m (← step m a 1) 2
  for r in [left,right] do
    for n in [1,2,3,4095] do trial p r n
  IO.println "Echo buffer: 2 lock depth faults, 2 worker cutoffs at site 27, 4 parser cutoffs."
  IO.println "Echo buffer: site 47 at tick 54, callback 13 at 55, 6 invalid inputs rejected."
