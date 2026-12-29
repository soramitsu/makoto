import HostCellNestedProgram

/-! Reach the bounded sender through both scheduler orders. Exercise
    actual host replies separately from the larger per-call budgets. -/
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

private def trial (p : Schema.Program) (a : Mutex.Table) (n lf : Nat) (ack : Int) : IO Unit := do
  let m := Nested.machine p
  let w := Positive.withTape (← thread a) (input n lf ack)
  unless (WorkerTurn.first w).status == n && Parser.length w == lf do failTest "input"
  let u ← step m (a.resume 2 14 w) 2
  let q ← thread u
  let some s := Positive.advanceFrame p q | failTest "parser entry"
  let some r := Parser.execute p s | failTest "parser failure"
  let some f := p.fns[7]? | failTest "worker"
  match r with
  | .limit c _ =>
    unless lf ≥ 3 && c.ticks == 64 do failTest "unexpected parser cutoff"
    let .fault .limit := m.dispatch q | failTest "parser fault"
  | .returned c mem =>
    let v := Parser.restore s c mem
    let some (.done sent initMem) := Complete.run p f 9 c mem | failTest "worker arm"
    let x := Positive.park v sent initMem
    let a := x.active
    let [⟨7,.block ⟨_,9⟩ :: .loop inner .body false :: .block ⟨_,16⟩ :: _,false,false⟩,
      ⟨14,_,false,false⟩] := a.ctrl.saved | failTest "caller control"
    let [up,caller] := a.data.host.calls.saved | failTest "caller activations"
    let some (.shared (.mutex 1)) := x.saved 1 | failTest "missing mutex"
    let some (.shared (.atomic 2)) := x.saved 2 | failTest "missing counter"
    let [(3,some ⟨26,[]⟩)] := a.data.host.calls.live.back | failTest "loan destination"
    let tick := if lf == 1 then 48 else 61
    unless sent.ticks == tick && c.ticks + 7 == tick && inner.site == 22 &&
        a.ctrl.live.fid == 5 && a.data.host.calls.live.fid == 5 &&
        a.data.host.calls.live.dst == some 27 && a.data.host.calls.live.views == [1] &&
        up.fid == 7 && caller.fid == 14 && (a.aux 1).isNone && (a.aux 2).isNone &&
        up.store.locals[26]? == some Full.empty && a.data.host.calls.room == 0 &&
        (store a).locals.take 4 == Complete.args w &&
        up.store.locals[4]? == (store a).locals[1]? &&
        up.store.locals[23]? == some (number lf .Usize) &&
        up.store.locals[16]? == some (number n .U64) &&
        up.store.locals[17]? == some (number 0 .U64) &&
        historySize a == historySize w + 1 do failTest "sender layout"
    if n == 1 && ack == 0 then
      let blank : Raw.Config Raw.Window := {c with live := {c.live with stack := []}}
      let clear (i : Nat) := HostLive.Machine.put mem.calls (EchoReceive.put (store v) i Full.empty)
      for i in [0,4,22] do
        unless (Complete.run p f 9 c {mem with calls := clear i}).isNone do
          failTest s!"accepted absent worker local {i}"
      unless (Complete.run p f 9 blank mem).isNone do failTest "accepted empty control"
      unless (Complete.run p f 9 c {mem with calls := {mem.calls with room := 0}}).isNone do
        failTest "accepted exhausted call depth"
      let some target := p.fns[5]? | failTest "missing target"
      let bodyless := {p with fns := p.fns.set 5 {target with body := none}}
      unless !EchoHandoff.verify bodyless && !Nested.check bodyless &&
          (Complete.run bodyless f 9 c mem).isNone do
        failTest "accepted missing sender body"
      for i in [:7] do
        let some (.cutoff stop prior) := Complete.run p f 9 {c with ticks := 64-i} mem
          | failTest "accepted short caller clock"
        unless stop.ticks == 64 && spent Raw.machine root.budget stop &&
            [26,27,28,30,31,34,35][i]? == some (Raw.Full.place Raw.machine stop.live.stack) &&
            prior.world.history.length == mem.world.history.length do failTest "wrong cutoff"
      let some (.done atEnd _) := Complete.run p f 9 {c with ticks := 57} mem
        | failTest "exact caller clock rejected"
      unless atEnd.live.fid == 5 && atEnd.ticks == 64 do failTest "exact caller clock"
    let some result := Nested.execute p x | failTest "sender failure"
    match result with
    | .limit z t =>
      unless z.ticks == 64 && spent Raw.machine root.budget z &&
          Raw.Full.place Raw.machine z.live.stack == (if lf == 1 then 16 else 2) &&
          t.world.history.length == historySize a + (if lf == 1 then 1 else 0) do
        failTest "wrong sender cutoff"
      let .fault .limit := m.dispatch q | failTest "lost sender fault"
      unless (Tasks.Selection.select m u 2 {}).isNone do failTest "sender advanced after cutoff"
    | .returned z t =>
      unless ack ≤ 0 && z.ticks == 62 && Raw.Full.place Raw.machine z.live.stack == 36 &&
          t.world.history.length == historySize a + 1 &&
          t.calls.live.store.locals[27]? == some (number 0 .Usize) &&
          t.calls.live.store.locals[26]? == some (.node (.record 0)
            [number 1 .Usize,number 0 .Usize,number ack .I64]) do failTest "sender return"
      let some sender := p.fns[5]? | failTest "missing sender"
      unless (Parser.run p sender 0 a.ctrl a.data.host).isNone do failTest "empty driver fuel"
      let live := a.data.host.calls.live
      for broken in [{live with back := []},{live with dst := some 26}] do
        let lost := {a.data.host.calls with live := broken}
        let changed := {a with data := {a.data with host := {a.data.host with calls := lost}}}
        unless (Nested.execute p {x with active := changed}).isNone do failTest "lost progress loan"
      let after ← thread (← step m u 2)
      let some (.shared (.mutex 1)) := after.aux 1 | failTest "lost lock on return"
      let some (.shared (.atomic 2)) := after.aux 2 | failTest "lost counter on return"
      let some (.cutoff stop prior) := Complete.run p f 3 after.ctrl after.data.host
        | failTest "worker advanced after return"
      unless stop.ticks == 64 && Raw.Full.place Raw.machine stop.live.stack == 38 &&
          prior.calls.live.store.locals[29]? == some (number 0 .U64) do failTest "wrong worker cutoff"

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some (p,s) := Decision.inspect bs | failTest "reviewed input"
  unless Nested.check p do failTest "program checks"
  let m := Nested.machine p
  let mut a := s.firstPool
  for _ in [:8] do a ← step m a 1
  let left ← step m a 2
  let right ← step m (← step m a 1) 2
  for r in [left,right] do
    for (n,lf,ack) in [(1,1,-1),(1,1,0),(1,1,1),(2,2,2),(3,3,3),(4096,1,1),(4096,2,1)] do
      trial p r n lf ack
  IO.println "Echo complete: 12 sender calls at ticks 48 and 61, 2 parser cutoffs in both orders."
  IO.println "Echo complete: 4 returns at tick 62, 8 sender cutoffs and 4 caller cutoffs at 64."
  IO.println "Echo nested: 8 broken writebacks and 4 empty driver budgets rejected."
  IO.println "Echo complete: 12 invalid inputs and 14 short worker clocks rejected."
