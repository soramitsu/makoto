import HostCellContinuousPlay
import HostCellRelayDeadline

open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
open WorkerTurn (Mem Config)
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

open Continuous

private def stream : HostLive.Machine.Tape emptyObs := fun i a =>
  let r : Host.Reply := match i with
    | 0 => ⟨1,List.replicate 4096 65⟩
    | 1 => ⟨1,List.replicate 4095 10⟩
    | 2 => ⟨2,[]⟩
    | 3 => ⟨1,List.replicate 4096 10⟩
    | 4 => ⟨0,[]⟩
    | _ => ⟨-1,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial r then ⟨r,ok⟩
  else Host.fallback emptyObs a.call a.initial

private def rights (w : Mutex.Start) : IO Unit := do
  let some (.shared (.mutex 1)) := w.aux 1 | failTest "lost mutex"
  let some (.shared (.atomic 2)) := w.aux 2 | failTest "lost counter"
  for i in [:48] do
    if i == 1 || i == 2 then
      unless (store w).locals[i]? == some Raw.Full.empty do failTest "occupied worker slot"
    else if (w.aux i).isSome then failTest "unexpected handle"

private def owners (r : Mutex.Table) (mu atom : Nat) : Bool :=
  let names := Accept.Owners.view (fun i => 10+i)
  let total := Accept.Owners.view (fun _ => 11)
  names.count r.tasks 11 == mu && names.count r.tasks 12 == atom &&
    total.count r.tasks 11 == mu + atom

private def retained (table : Mutex.Table) : IO Unit := do
  rights (← thread table)
  unless owners table 2 2 do failTest "shared roots changed"

private def completed (table : Mutex.Table) (w : Mutex.Start) : IO Unit := do
  let some (.live 10 z) := table.tasks.read 1 | failTest "lost parent"
  unless owners table 1 1 do failTest "worker aliases after exit"
  let lost := table.resume 1 10 {z with aux := setSlot z.aux 12 none}
  let wrong := table.resume 1 10 {z with aux := setSlot z.aux 17 (z.aux 12)}
  let stale := table.resume 2 14 w
  for (edit,mu,atom) in [(lost,0,1),(wrong,2,0),(stale,2,2)] do
    unless owners edit mu atom && !owners edit 1 1 do failTest "missed ownership change"

private def conversion (m : Mutex.Machine) (table : Mutex.Table)
    (pending : Bool) (copies : Nat) : IO Mutex.Table := do
  let some (.live 10 before) := table.tasks.read 1 | failTest "missing parent"
  unless before.ctrl.ticks == (if pending then 62 else 64) do failTest "parent clock"
  let moved ← if pending then step m table 1 else pure table
  let some (.live 10 after) := moved.tasks.read 1 | failTest "missing converted parent"
  unless after.ctrl.ticks == 64 && owners moved copies copies do failTest "conversion"
  let .fault .limit := m.dispatch after | failTest "parent cutoff"
  for i in [0,1,3] do
    if (Tasks.Selection.select m moved i {grant := true}).isSome then failTest s!"unexpected task {i}"
  return moved

private def cutoff (p : Schema.Program) (f : Schema.Func) (b : Raw.Budget) (c : Config) (m : Mem)
    (site : Nat) : IO Unit := do
  unless spent Raw.machine b c do failTest "missing clock guard"
  let .abort .steps := (Raw.step Raw.machine p b {} c).status | failTest "raw cutoff"
  let .rejected .limit loc ticks := Raw.Full.drive Raw.machine eng p f b 1 c m |
    failTest "interpreter cutoff"
  unless loc == site && ticks == c.ticks+1 do failTest "cutoff instruction"

private def deadline (p : Schema.Program) (f : Schema.Func) (q : Mutex.Start) (total : Nat) :
    IO Unit := do
  let exactBudget : Raw.Budget := ⟨total,4⟩
  let low : Raw.Budget := ⟨total-1,4⟩
  let some z := endAt p exactBudget q | failTest "exact return"
  unless z.ticks == total && total == q.ctrl.ticks+7 do failTest "seven-tick threshold"
  for extra in [:7] do
    if (endAt p ⟨q.ctrl.ticks+extra,4⟩ q).isSome then failTest "early return"
  let some (c,m) := Continuous.run p f low 4 q.ctrl q.data.host | failTest "short tail"
  let some v := drops p low c | failTest "short drops"
  let some (y,u) := Continuous.run p f low 1 v m | failTest "short worker return"
  unless y.live.fid == 14 && y.saved.isEmpty && y.ticks == low.steps do failTest "saved caller"
  cutoff p f low y u 1

private def trial (p : Schema.Program) (table : Mutex.Table) (pending : Bool)
    (tape : HostLive.Machine.Tape emptyObs) (locks received sent : Nat) (old : Int)
    (expected : Nat) : IO Unit := do
  let w ← thread table
  let b : Raw.Budget := ⟨700,4⟩
  let a := (table.resume 2 14 (beginWorker b w tape)).replaceCell 2
    (some ⟨.atomic,3,EchoCounter.word old⟩)
  let m := Relay.Schedule.mixed p b
  let mut prior := a
  for _ in [1:locks] do
    retained prior
    let _ ← conversion m prior pending 2
    let some next := Rounds.next p b prior | failTest "lock prefix"
    prior := next
  if locks > 0 then
    retained prior
    let _ ← conversion m prior pending 2
  let some ready := Rounds.trace p b locks a | failTest "receive"
  retained ready
  let moved ← conversion m ready pending 2
  unless Tasks.Selection.readCell ready 1 .mutex 2 == some (EchoLock.stats received sent) &&
      Tasks.Selection.readCell ready 2 .atomic 3 == some (EchoCounter.word old) do
    failTest s!"recorded {received}/{sent}"
  let some counted := Rounds.next p b ready | failTest "counter"
  let q ← thread counted
  retained counted
  let _ ← conversion m counted pending 2
  let some f := p.fns[7]? | failTest "worker function"
  let some cleared := WorkerTurn.release f q.aux | failTest "release"
  unless (List.range 48).all fun i => (cleared i).isNone do failTest "residual handle"
  for i in [1,2] do
    let s := store q
    let t := {s with locals := s.locals.set i (number 0 .U64)}
    let stale := {q with data := HostBox.commit q.data ⟨t,q.data.next,q.data.stock⟩}
    let wrong := {q with aux := setSlot q.aux i (q.aux (3-i))}
    if (Rounds.next p b (counted.resume 2 14 stale)).isSome then failTest "accepted occupied slot"
    if (Rounds.next p b (counted.resume 2 14 wrong)).isSome then failTest "accepted wrong handle"
  unless (store q).locals[35]? == some (EchoCounter.word old) &&
      Tasks.Selection.readCell counted 2 .atomic 3 == some (EchoCounter.word ((old+1) % (2:Int)^64)) do
    failTest "counter writeback"
  let some z := endAt p b q | failTest "return"
  unless z.ticks == expected do failTest "total time"
  deadline p f q expected
  let some result := Rounds.next p b counted | failTest "worker exit"
  let some (.done 14 v) := result.tasks.read 2 | failTest "missing completion"
  completed result q
  let _ ← conversion m result pending 1
  if pending then
    let continued ← step m moved 2
    let shifted ← thread continued
    unless shifted.ctrl.ticks == q.ctrl.ticks && (store shifted).locals[35]? == some (EchoCounter.word old) &&
        Tasks.Selection.readCell continued 2 .atomic 3 == Tasks.Selection.readCell counted 2 .atomic 3 do
      failTest "interleaved counter"
    let finished ← step m continued 2
    let some (.done 14 answer) := finished.tasks.read 2 | failTest "interleaved return"
    unless answer == Raw.Full.unit && owners finished 1 1 do failTest "interleaved release"
  unless v == Raw.Full.unit && (Rounds.next p b result).isNone do failTest "second exit"
  for cell in [none,some ⟨.mutex,3,EchoCounter.word 0⟩,some ⟨.atomic,3,EchoCounter.word (-1)⟩] do
    if (Rounds.next p b (ready.replaceCell 2 cell)).isSome then failTest "invalid atomic"
  if (Rounds.next p ⟨z.ticks-1,4⟩ counted).isSome then failTest "missing final tick"
  if (Rounds.next p b (counted.resume 2 14 {q with aux := fun _ => none})).isSome then
    failTest "missing drops"

private def refused (p : Schema.Program) (b : Raw.Budget) (a : Mutex.Table) : IO Unit := do
  let m := Relay.Schedule.mixed p b
  let w ← thread a
  let .fault .invalid := m.dispatch w | failTest "missing replay fallback"
  unless (Rounds.next p b a).isNone && (Tasks.Selection.select m a 2 {grant := true}).isNone do
    failTest "continued after refusal"
  retained a

private def shortBudget (p : Schema.Program) (a : Mutex.Table) (pending : Bool) : IO Unit := do
  let w ← thread a
  let tape := input 0 1 0
  let some f := p.fns[7]? | failTest "launch function"
  for steps in [0,1] do
    let low : Raw.Budget := ⟨steps,4⟩
    let start := beginWorker low w tape
    cutoff p f low start.ctrl start.data.host 0
    if (Rounds.next p low (a.resume 2 14 start)).isSome then failTest "unexpected launch"
  let zero : Raw.Budget := ⟨0,4⟩
  refused p zero (a.resume 2 14 (beginWorker zero w tape))
  let b : Raw.Budget := ⟨26,4⟩
  let start := a.resume 2 14 (beginWorker b w tape)
  let some after := Rounds.next p b start | failTest "missing worker prefix"
  unless Tasks.Selection.readCell after 2 .atomic 3 == some (EchoCounter.word 1) do
    failTest "missing counter write"
  refused p b after
  let exactBudget : Raw.Budget := ⟨27,4⟩
  let some full := Rounds.trace p exactBudget 2 (a.resume 2 14 (beginWorker exactBudget w tape)) |
    failTest "two-turn finish"
  let some (.done 14 answer) := full.tasks.read 2 | failTest "missing two-turn result"
  unless answer == Raw.Full.unit && Tasks.Selection.readCell full 2 .atomic 3 ==
      Tasks.Selection.readCell after 2 .atomic 3 do failTest "changed write at exact budget"
  if pending then
    let m := Relay.Schedule.mixed p b
    let moved ← step m after 1
    refused p b moved
    let some (.live 10 parent) := moved.tasks.read 1 | failTest "lost parent before refusal"
    let .fault .limit := m.dispatch parent | failTest "parent cutoff after worker refusal"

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
  for (order,pending) in [(left,true),(right,false)] do
    shortBudget p order pending
    trial p order pending (input 1 1 0) 1 1 0 0 106
    trial p order pending stream 3 3 2 0 300
    trial p order pending (input 0 1 0) 0 0 0 ((2:Int)^64-1) 27
  IO.println "Echo rounds completed at ticks 27, 106 and 300 in both orders."
  IO.println "Echo rounds checked split input, wraparound and 36 refused continuations."
  IO.println "Echo worker rights: 6 complete releases, 12 occupied slots and 12 wrong handles refused."
  IO.println "Echo worker ownership matched 26 prefixes and detected 18 edited task tables."
  IO.println "Echo interleaving checked 13 parent conversions, 26 cutoffs and 3 resumed completions."
  IO.println "Echo worker replay refused 5 live selections at zero budget or after a counter update."
  IO.println "Echo deadlines checked 4 launch limits, 6 caller return limits and 6 exact seven-tick endings."
