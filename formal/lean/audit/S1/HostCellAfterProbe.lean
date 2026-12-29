import HostCellAfterProgram

/-! Keep the released worker allowance separate from clock controls.
    For the latter, give the sender an earlier starting tick to get
    both a full and a short return, then exercise every refusal site. -/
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

private def historySize (x : Mutex.Start) := x.data.host.world.history.length


private def checkSaved (w q : Mutex.Start) : IO Unit := do
  let some (.shared (.mutex 1)) := q.aux 1 | failTest "mutex"
  let some (.shared (.atomic 2)) := q.aux 2 | failTest "counter"
  unless q.ctrl.saved.length == w.ctrl.saved.length &&
      q.data.host.calls.saved.length == w.data.host.calls.saved.length &&
      q.ctrl.live.fid == 7 && q.data.host.calls.live.fid == 7 &&
      (store q).locals[1]? == some Full.empty && (store q).locals[2]? == some Full.empty do
    failTest "worker restore"

private def trial (p : Schema.Program) (table : Mutex.Table) (ack : Nat) : IO Unit := do
  let m := Nested.After.machine p
  let w := Positive.withTape (← thread table) (input 1 1 ack)
  let u ← step m (table.resume 2 14 w) 2
  let q ← thread u
  let some s := Positive.advanceFrame p q | failTest "parser entry"
  let some (.returned c mem) := Parser.execute p s | failTest "parser return"
  let v := Parser.restore s c mem
  let some f := p.fns[7]? | failTest "worker"
  let some (.done sent initMem) := Complete.run p f 9 c mem | failTest "worker arm"
  let x := Positive.park v sent initMem
  let .fault .limit := m.dispatch q | failTest "released allowance"
  unless (Tasks.Selection.select m u 2 {}).isNone do failTest "dispatch after cutoff"
  if ack == 0 then
    let .next a := Nested.action p x | failTest "short send"
    let some (.cutoff stop prior) := Nested.After.execute p a | failTest "worker cutoff"
    unless a.ctrl.ticks == 62 && stop.ticks == 64 && Raw.Full.place Raw.machine stop.live.stack == 38 &&
        prior.calls.live.store.locals[29]? == some (number 0 .U64) do failTest "site 38"
    checkSaved w (Nested.After.resume a stop prior)
  else
    let some (.limit stop _) := Nested.execute p x | failTest "sender cutoff"
    unless stop.ticks == 64 && Raw.Full.place Raw.machine stop.live.stack == 16 do failTest "site 16"
  let earlier := Positive.park v {sent with ticks := 20} initMem
  let .next a := Nested.action p earlier | failTest "clock control"
  let .next done := Nested.After.action p earlier | failTest "post-send control"
  let cost := if ack == 0 then 8 else 6
  let site := if ack == 0 then 47 else 44
  unless done.ctrl.ticks == a.ctrl.ticks + cost &&
      Raw.Full.place Raw.machine done.ctrl.live.stack == site do failTest "branch control"
  for i in [:cost] do
    let small := {a with ctrl := {a.ctrl with ticks := 64-i}}
    let some (.cutoff stop prior) := Nested.After.execute p small | failTest "missing cutoff"
    unless stop.ticks == 64 && spent Raw.machine root.budget stop &&
        Raw.Full.place Raw.machine stop.live.stack == 36+i &&
        prior.world.history.length == historySize a do failTest "wrong offset"
    checkSaved w (Nested.After.resume small stop prior)
  let exact := {a with ctrl := {a.ctrl with ticks := 64-cost}}
  let some (.done atEnd after) := Nested.After.execute p exact | failTest "exact clock"
  let last := Nested.After.resume exact atEnd after
  checkSaved w last
  unless atEnd.ticks == 64 && Raw.Full.place Raw.machine atEnd.live.stack == site &&
      historySize a == historySize last && (store last).locals[17]? == some (number ack .U64) &&
      (store last).locals[18]? == some (bit (ack == 0)) do failTest "wrong branch"
  for i in [23,27] do
    let calls := HostLive.Machine.put a.data.host.calls (EchoReceive.put (store a) i Full.empty)
    let lost := {a with data := {a.data with host := {a.data.host with calls}}}
    if (Nested.After.execute p lost).isSome then failTest "missing count"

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
  for r in [left,right] do
    for ack in [0,1] do trial p r ack
  IO.println "Echo count: both orders reached sender limit at site 16 and worker limit at site 38."
  IO.println "Echo clock controls: 28 cutoff positions, 4 exact returns to sites 44 and 47, 8 absent counts rejected."
