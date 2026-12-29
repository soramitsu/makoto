import HostCellPostCountProgram
import HostCellPostCountTrace

/-! Replay both reviewed task orders. Leave the release allowance
    unchanged and use separate clock controls to reach site 47.
    Test capture, first helper refusal, ordinary and saturated
    callbacks, and replay of the exact nested choices on the clock. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo complete " ++ msg))

private def step (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m r i {grant := true} | failTest s!"stalled task {i}"
  return u

private def thread (r : Mutex.Table) : IO Mutex.Start := do
  let some (.live 14 q) := r.tasks.read 2 | failTest "lost worker"
  return q

private def payload (lf : Nat) : Host.Bytes :=
  List.replicate (lf-1) 70 ++ [10] ++ List.replicate (4096-lf) 10

private def input (n lf : Nat) (ack : Int) : HostLive.Machine.Tape emptyObs := fun i a =>
  let r : Host.Reply := match i with
    | 0 => ⟨n,payload lf⟩
    | 1 => ⟨ack,[]⟩
    | _ => ⟨-1,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs a.call a.initial


open Nested.After.PostCount

private def response (p : Schema.Program) (a : Mutex.Start) (req : EchoLock.Request)
    (r s : Int) : IO Nat := do
  let old := EchoLock.stats r s
  let maxTime : Raw.Budget := ⟨26,2⟩
  let .success out := entered p maxTime req old | failTest "insufficient allowance"
  let used := out.state.ticks
  unless 0 < used && used ≤ 26 do failTest "wrong charge"
  let new := EchoLock.Record.recValue r s 1 0
  for n in [:27] do
    let total : Raw.Budget := ⟨a.ctrl.ticks + 1 + n,a.ctrl.saved.length + 3⟩
    let b := allowance total a
    let ⟨.call,.running,child⟩ := Raw.step Raw.machine p total {} a.ctrl | failTest "child entry"
    unless b.depth == 2 && b.steps == n && child.ticks == a.ctrl.ticks + 1 do
      failTest "restarted clock"
    let some last := out.choices.getLast? | failTest "missing return advice"
    let (status,before) := Raw.run Raw.machine p total child out.choices.dropLast
    let (status,done) := match status with
      | .running =>
        let e := Raw.step Raw.machine p total last before
        (e.status,e.state)
      | _ => (status,before)
    match entered p b req old with
    | .success o =>
      let .switched := status | failTest "unlock"
      unless used ≤ n && o.state.ticks == used && done.ticks == a.ctrl.ticks + 1 + used &&
          done.live.fid == 7 && done.saved.length == a.ctrl.saved.length &&
          o.memory.live.store.locals[0]? == some new && o.value == Raw.Full.unit do
        failTest "successful callback"
    | .rejected .limit _ ticks =>
      let .abort .steps := status | failTest "missing nested stop"
      unless n < used && ticks == n + 1 do failTest "wrong step limit"
    | _ => failTest "unexpected callback fault"
  return used

private def trial (p : Schema.Program) (table : Mutex.Table) : IO (Nat × Nat) := do
  let m := Nested.After.PostCount.machine p
  let w := Positive.withTape (← thread table) (input 1 1 0)
  let u ← step m (table.resume 2 14 w) 2
  let q ← thread u
  let .fault .limit := m.dispatch q | failTest "released worker must stop"
  let some s := Positive.advanceFrame p q | failTest "parser entry"
  let some (.returned c mem) := Parser.execute p s | failTest "parser return"
  let v := Parser.restore s c mem
  let some f := p.fns[7]? | failTest "worker"
  let some (.done sent initMem) := Complete.run p f 9 c mem | failTest "worker arm"
  let earlier := Positive.park v {sent with ticks := 20} initMem
  let .next a := Nested.After.action p earlier | failTest "clock control"
  let .withLock 1 2 _ := Nested.After.PostCount.action p earlier | failTest "mutex dispatch"
  let .block win :: _ := a.ctrl.live.stack | failTest "worker stack"
  let some (instr,_) := Raw.machine.fetch win | failTest "lock position"
  let some req := EchoLock.capture p instr (Buffer.handles a) | failTest "capture"
  unless instr.site == 47 && req.id == 1 && req.got == number 1 .U64 &&
      req.put == number 0 .U64 do failTest "wrong mutex arguments"
  for slot in [16,17] do
    let lost := EchoReceive.put (store a) slot Full.empty
    if (EchoLock.capture p instr {Buffer.handles a with store := lost}).isSome then
      failTest "accepted absent argument"
  for i in [62,63,64] do
    let ctrl := {a.ctrl with ticks := i}
    let shallow : Raw.Budget := ⟨64,2⟩
    match (Raw.step Raw.machine p shallow {} ctrl).status with
    | .abort .depth => unless i < 64 do failTest "depth before steps"
    | .abort .steps => unless i == 64 do failTest "early cutoff"
    | _ => failTest "unexpected shallow result"
    if i == 64 then
      let .fault .limit := Buffer.lock p {a with ctrl} | failTest "site 47 past limit"
    else
      let ⟨.call,.running,child⟩ := Raw.step Raw.machine p root.budget {} ctrl
        | failTest "callback entry"
      let .error .limit := Buffer.callback p (Buffer.residual ctrl) req (EchoLock.stats 0 0)
        | failTest "unexpected callback outcome"
      match (Raw.step Raw.machine p root.budget {} child).status with
      | .abort .steps => unless i == 63 do failTest "unexpected step limit"
      | .abort .depth => unless i == 62 do failTest "unexpected depth limit"
      | _ => failTest "unexpected helper entry"
  return (← response p a req 0 0,← response p a req EchoLock.Record.top 1)

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Decision.inspect bs | failTest "reviewed input"
  unless Nested.check p do failTest "program checks"
  let m := Nested.After.PostCount.machine p
  let mut a := s.firstPool
  for _ in [:8] do a ← step m a 1
  let left ← step m a 2
  let right ← step m (← step m a 1) 2
  let l ← trial p left
  let r ← trial p right
  unless l == r do failTest "inconsistent charges"
  IO.println s!"Echo recording controls: both orders, 108 residual runs, ordinary {l.1} ticks, saturated {l.2} ticks."
