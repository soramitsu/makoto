import HostCellChoicesSafety

/-! Observe actual scheduler decisions as well as the faults hidden by
    the continuing-pool selector. The service sentinel stops at handoff. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (grant root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo choices " ++ why))

private def step (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) (yes : Bool := false) :
    IO Mutex.Table := do
  let some t := Tasks.Selection.select m r i {grant := yes} | bad s!"missing task {i} transition"
  return t

private def thread (r : Mutex.Table) (i tag : Nat) : IO Mutex.Start := do
  let some (.live t q) := r.tasks.read i | bad s!"lost task {i}"
  unless t == tag do bad s!"wrong task {i} tag"
  return q

private def registry (r : Mutex.Table) : IO Unit := do
  unless r.cells.next == 3 &&
      Tasks.Selection.readCell r 1 .mutex 2 == some (EchoLock.stats 0 0) &&
      Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word 0) do bad "changed registry"

private def handles (q : Mutex.Start) (a b : Nat) : IO Unit := do
  let some (.shared (.mutex 1)) := q.aux a | bad s!"mutex at {a}"
  let some (.shared (.atomic 2)) := q.aux b | bad s!"counter at {b}"
  unless (store q).locals[a]? == some Full.empty && (store q).locals[b]? == some Full.empty &&
      q.data.next == 2 && q.data.host.world.history.length == 4 do bad "ordinary frame or cursor"


private def decision (yes : Bool) : Choices.Decision :=
  {grant := yes, answer := some (number 93 .I64),
   lock := some (fun i => i == 17,number 42 .I64,number 73 .I64)}

private def selectedPool (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) (yes : Bool) :
    IO Mutex.Table := do
  let some t := Tasks.Selection.select m r i (decision yes) | bad s!"lost mixed decision {i}"
  return t

private def absent (m : Mutex.Machine) (r : Mutex.Table) (worker : Bool) : IO Nat := do
  let ids := if worker then [0,3,17,2^32] else [0,2,3,17,2^32]
  for i in ids do
    if (r.tasks.read i).isSome then bad s!"unexpected slot {i}"
    for yes in [false,true] do
      if (Tasks.Selection.select m r i (decision yes)).isSome then bad s!"unexpected task {i}"
  return 2 * ids.length

private def fault (m : Mutex.Machine) (q : Mutex.Start) (expected : Full.Fault) : IO Unit := do
  let .fault why := m.dispatch q | bad "not a fault"
  unless why == expected do bad s!"expected {repr expected}, obtained {repr why}"

/-- A distinguishable stop marker. It cannot report a successful service. -/
private def marker (w : Mutex.Start) : Mutex.Act :=
  if w.ctrl.live.fid == 7 && w.ctrl.ticks == 1 && w.data.host.calls.live.fid == 7 &&
      w.data.host.calls.room == 1 && (store w).locals == (EchoStart.entry 1 0).locals then
    .fault .trapped
  else .fault .invalid

private def cutoff (p : Schema.Program) (old m : Mutex.Machine) (r : Mutex.Table)
    (yes : Bool) : IO Unit := do
  let q ← thread r 1 10
  handles q 12 17
  registry r
  let j := Post.selected yes
  unless q.ctrl.ticks == 64 && place machine q.ctrl.live.stack == (if yes then 59 else 58) &&
      spent machine root.budget q.ctrl do bad "wrong parent cutoff"
  let .abort .steps := (Raw.step machine p root.budget
    (Post.advice j (Post.nextSite j)) q.ctrl).status | bad "raw step continued"
  fault old q .invalid
  fault m q .limit
  for bit in [false,true] do
    if (Tasks.Selection.select m r 1 (decision bit)).isSome then bad "continued at budget"
  for edit in [{q with ctrl := {q.ctrl with ticks := 63}},
      {q with ctrl := {q.ctrl with live := {q.ctrl.live with stack := []}}}] do
    if spent machine root.budget edit.ctrl then bad "negative control still at limit"
    fault m edit .invalid

private def handoff (old m : Mutex.Machine) (r : Mutex.Table) : IO Unit := do
  let w ← thread r 2 14
  handles w 1 2
  let [frame] := w.ctrl.saved | bad "missing worker caller"
  unless frame.fid == 14 && w.ctrl.live.fid == 7 && w.ctrl.ticks == 1 &&
      !spent machine root.budget w.ctrl do bad "unexpected service state"
  fault old w .invalid
  fault m w .trapped
  fault m {w with ctrl := {w.ctrl with live := {w.ctrl.live with fid := 8}}} .invalid
  if (Tasks.Selection.select m r 2 {}).isSome then bad "sentinel continued"

def main (files : List String) : IO Unit := do
  let [file] := files | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some (s,_,_,z,_) := Accept.inspect p | bad "unchecked scheduler"
  unless (EchoParent.Launch.inspect p).isSome do bad "missing launch contract"
  let old := Choices.legacy p grant
  let m := Choices.machine p grant marker
  let zero := EchoCounter.word 0
  let one := EchoCounter.word 1
  let top := EchoCounter.word (2^64 - 1)
  unless old.wrap 3 zero one == zero && m.wrap 3 zero one == one &&
      m.wrap 3 top one == zero do bad "counter addition"
  let mut r := s.firstPool
  for ticks in [29,30,33,34,35,38,57] do
    r ← step m r 1
    let q ← thread r 1 10
    unless q.ctrl.ticks == ticks && r.tasks.next == 2 do bad s!"parent tick {ticks}"
  let launch ← thread r 1 10
  unless launchCheck launch do bad "launch"
  let mut rejected ← absent m r false
  for yes in [false,true] do
    unless (Post.validate p z (Post.selected yes)).isSome do bad "unverified post-spawn path"
    let post ← selectedPool m r 1 yes
    let q ← thread post 1 10
    unless q.ctrl.ticks == 62 && place machine q.ctrl.live.stack == 55 do bad "post-fork"
    rejected := rejected + (← absent m post yes)
    let parent ← selectedPool m post 1 (!yes)
    cutoff p old m parent yes
    rejected := rejected + (← absent m parent yes)
    if yes then
      let child ← selectedPool m post 2 true
      handoff old m child
      rejected := rejected + (← absent m child true)
      let childThenParent ← selectedPool m child 1 false
      let parentThenChild ← selectedPool m parent 2 false
      for final in [childThenParent,parentThenChild] do
        cutoff p old m final true
        handoff old m final
        rejected := rejected + (← absent m final true)
  unless rejected == 70 do bad s!"missing absent decisions {rejected}"
  IO.println "Echo choices: fork at 57, refusal and grant at 62, parent at 64 sites 58/59."
  IO.println "Echo choices: legacy invalid, corrected limit, raw abort steps. Worker 14->7 at tick 1 delegated in both orders."
  IO.println "Echo choices: checked counter 0+1=1 and u64 maximum+1=0."
  IO.println s!"Echo choices: {rejected} absent selections rejected, early or empty parent and wrong worker refused."
