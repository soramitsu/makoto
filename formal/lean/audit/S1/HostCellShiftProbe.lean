import HostCellShiftProgram

/-! Exercise a full send with an earlier sender clock. Compare the
    standalone shift to the nested worker on the same advice. Use
    distinct bytes to check the suffix move, then test the exact
    control cutoffs through the stage guard. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo shift " ++ msg))

private def step (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m r i {grant := true} | failTest s!"stalled task {i}"
  return u

private def thread (r : Mutex.Table) : IO Mutex.Start := do
  let some (.live 14 q) := r.tasks.read 2 | failTest "lost worker"
  return q

private def payload (lf : Nat) : Host.Bytes :=
  List.replicate (lf-1) 70 ++ [10] ++ List.replicate (4096-lf) 75

private def input (n lf : Nat) (ack : Int) : HostLive.Machine.Tape emptyObs := fun i a =>
  let r : Host.Reply := match i with
    | 0 => ⟨n,payload lf⟩
    | 1 => ⟨ack,[]⟩
    | _ => ⟨-1,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs a.call a.initial


open Nested.After.Shift

private def stepLocal (p : Schema.Program) (f : Schema.Func) (b : Raw.Budget)
    (c : WorkerTurn.Config) (m : WorkerTurn.Mem) (a : Raw.Advice) :
    IO (WorkerTurn.Config × WorkerTurn.Mem) := do
  let .ok ⟨stage,d,none⟩ := effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f m c.live.stack
    | failTest "nested effect"
  unless WorkerTurn.matchesAdvice d a do failTest "advice mismatch"
  let ⟨_,.running,t⟩ := Raw.step Raw.machine p b a c | failTest "expected paid step"
  return (t,stage)

private def trial (p : Schema.Program) (table : Mutex.Table) (n : Nat) : IO Nat := do
  let m := Nested.After.machine p
  let w := Positive.withTape (← thread table) (input n 1 1)
  let u ← step m (table.resume 2 14 w) 2
  let q ← thread u
  let some s := Positive.advanceFrame p q | failTest "parser entry"
  let some (.returned c mem) := Parser.execute p s | failTest "parser return"
  let v := Parser.restore s c mem
  let some f := p.fns[7]? | failTest "worker"
  let some (.done sent initMem) := Complete.run p f 9 c mem | failTest "sender call"
  let earlier := Positive.park v {sent with ticks := 20} initMem
  let .next y := Nested.After.action p earlier | failTest "counted send"
  unless Raw.Full.place Raw.machine y.ctrl.live.stack == 44 do failTest "shift site"
  let some g := p.fns[6]? | failTest "shift target"
  let some code := g.body | failTest "shift body"
  let stream := y.data.host.calls.input
  let buf := Complete.buffer w
  let .success large := invoke p ⟨40,1⟩ code stream buf n 1 | failTest "reference shift"
  let used := large.state.ticks
  let total : Raw.Budget := ⟨y.ctrl.ticks + 1 + used + 4,3⟩
  let (first,inside) ← stepLocal p f total y.ctrl y.data.host {}
  unless first.live.fid == 6 && inside.calls.live.fid == 6 && first.ticks == y.ctrl.ticks + 1 do
    failTest "callee entry"
  let .success exactOut := invoke p ⟨used,1⟩ code stream buf n 1 | failTest "exact budget"
  let .rejected .limit _ bad := invoke p ⟨used-1,1⟩ code stream buf n 1 | failTest "short budget"
  unless bad == used do failTest "short budget charge"
  let mut cursor := first
  let mut localMem := inside
  for a in exactOut.choices do
    let (stage,data) ← stepLocal p g total cursor localMem a
    cursor := stage
    localMem := data
  unless cursor.live.fid == 7 && cursor.ticks == first.ticks + used &&
      localMem.calls.live.fid == 7 && Raw.Full.place Raw.machine cursor.live.stack == 45 &&
      localMem.calls.live.store.locals[4]? == exactOut.memory.live.store.locals[0]? do
    failTest "exclusive answer"
  for left in [:4] do
    let b := {total with steps := cursor.ticks + left}
    let (.abort .steps,_) := Raw.run Raw.machine p b cursor (replies (n-1)) | failTest "tail limit"
  for a in replies (n-1) do
    let (stage,data) ← stepLocal p f total cursor localMem a
    cursor := stage
    localMem := data
  let target := if n == 1 then 47 else 24
  let result : Raw.Full.Store := localMem.calls.live.store
  let some (Raw.Full.Value.node .array raw) := result.locals[4]? | failTest "missing buffer"
  unless cursor.ticks == total.steps && cursor.saved.length == y.ctrl.saved.length &&
      localMem.calls.saved.length == y.data.host.calls.saved.length &&
      localMem.world.history.length == y.data.host.world.history.length &&
      Raw.Full.place Raw.machine cursor.live.stack == target &&
      result.locals[5]? == some (number (n-1 : Nat) .Usize) &&
      result.locals[16]? == some (number n .U64) &&
      result.locals[17]? == some (number 1 .U64) &&
      result.locals[18]? == some (bit false) &&
      raw.length == 4096 && (n == 1 || raw[0]? == some (number 75 .U8)) do
    failTest "suffix or stage site"
  return used

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Decision.inspect bs | failTest "reviewed input"
  unless Nested.check p do failTest "program checks"
  let m := Nested.After.machine p
  let mut a := s.firstPool
  for _ in [:8] do a ← step m a 1
  let left ← step m a 2
  let right ← step m (← step m a 1) 2
  let emptyCost ← trial p left 1
  let b ← trial p right 2
  IO.println s!"Echo shift controls: callee ticks {emptyCost} and {b}, 8 guard cutoffs, next sites 47 and 24."
