import HostCellMinimumProgram

/-! Exercise both scheduler orders and distinguish the parser,
    sender, and count-update limits. Check the timing comparisons
    and reject shortened or malformed code controls. -/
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


open Nested.After.Minimum

private def checks (p : Schema.Program) : IO Unit := do
  unless verified p do failTest "minimum execution cost"
  let some frame := p.fns[20]? | failTest "missing parser"
  let some code := frame.body | failTest "missing code"
  let some h := Frame.shape code | failTest "missing guard"
  if cert p 24 7 h.visit then failTest "inflated frame bound"
  if cert p 0 1 h.visit then failTest "unpaid search"
  let some sender := p.fns[5]? | failTest "missing sender"
  let some body := sender.body | failTest "missing sender code"
  let some layout := header body | failTest "missing sender guard"
  if cert p 24 11 layout.sent then failTest "inflated sender bound"
  let short := {sender with body := some body.tail}
  if costs {p with fns := p.fns.set 5 short} then failTest "omitted setup"
  let noGuard := {frame with body := some code.tail}
  if guardCost {p with fns := p.fns.set 20 noGuard} then failTest "omitted parser guard"

private def trial (p : Schema.Program) (table : Mutex.Table) (lf : Nat) (ack : Int) : IO Unit := do
  let m := Nested.After.PostCount.machine p
  let w := Positive.withTape (← thread table) (input lf lf ack)
  let u ← step m (table.resume 2 14 w) 2
  let q ← thread u
  let .fault .limit := m.dispatch q | failTest "worker must stop"
  unless (Tasks.Selection.select m u 2 {}).isNone do failTest "continued scheduler"
  let some s := Positive.advanceFrame p q | failTest "parser entry"
  unless s.active.ctrl.ticks == 27 do failTest "wrong parser start"
  let some a := Parser.execute p s | failTest "parser execution"
  match a with
  | .limit c _ => unless lf == 4 && c.ticks == 64 do failTest "parser stop"
  | .returned c mem =>
    unless lf == 1 && c.ticks == 41 do failTest "parser return"
    let some f := p.fns[7]? | failTest "worker"
    let some (.done sent initMem) := Complete.run p f 9 c mem | failTest "worker arm"
    unless sent.ticks == 48 do failTest "sender start"
    let x := Positive.park (Parser.restore s c mem) sent initMem
    if ack == 1 then
      let some (.limit stop _) := Nested.execute p x | failTest "sender cutoff"
      unless stop.ticks == 64 && Raw.Full.place Raw.machine stop.live.stack == 16 do failTest "site 16"
    else
      let .next ret := Nested.action p x | failTest "short write"
      let some (.cutoff stop _) := Nested.After.execute p ret | failTest "count cutoff"
      unless ret.ctrl.ticks == 62 && stop.ticks == 64 &&
          Raw.Full.place Raw.machine stop.live.stack == 38 do failTest "site 38"

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Decision.inspect bs | failTest "reviewed input"
  checks p
  let m := Nested.After.PostCount.machine p
  let mut a := s.firstPool
  for _ in [:8] do a ← step m a 1
  let left ← step m a 2
  let right ← step m (← step m a 1) 2
  for r in [left,right] do
    for ack in [-1,0,1] do trial p r 1 ack
    trial p r 4 0
  IO.println "Echo minimum: parser 14, sender 14, both orders reached limits, 8 tapes and 5 controls."
