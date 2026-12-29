import HostCellScheduled

/-! Use one dispatcher and the decoded Echo parent state throughout.
    The worker turn begins in the pool produced by the granted fork.
    No network operation is performed outside the admitted host model. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo dispatch " ++ why))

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

private def caller (r : Mutex.Table) (yes : Bool) : IO Unit := do
  registry r
  let q ← thread r 1 10
  handles q 12 17
  unless q.ctrl.live.fid == 10 && q.ctrl.ticks == 62 && place machine q.ctrl.live.stack == 55 &&
      (store q).locals[27]? == some (number 1 .I64) &&
      (store q).locals[21]? == some (number 0 .U64) &&
      (store q).locals[35]? == some Full.empty &&
      [31,32,33,34].all (hole q) do bad "caller slots after fork"
  if yes then
    let some (.optional (some (.task 2))) := q.aux 35 | bad "granted task id"
    unless r.tasks.next == 3 do bad "missing new task"
  else
    let some (.optional none) := q.aux 35 | bad "missing denial"
    unless r.tasks.next == 2 && (r.tasks.read 2).isNone do bad "worker on denial"

private def paused (m : Mutex.Machine) (r : Mutex.Table) (yes : Bool) : IO Unit := do
  registry r
  let q ← thread r 1 10
  handles q 12 17
  unless q.ctrl.ticks == 64 && place machine q.ctrl.live.stack == (if yes then 59 else 58) &&
      (q.aux 35).isNone && (q.aux 36).isNone do bad "pause location"
  if yes then
    let some (.variant 4 0 [.task 2]) := q.aux 37 | bad "missing worker right"
    unless (q.aux 38).isNone do bad "spurious denial"
  else
    let some (.record 3 []) := q.aux 38 | bad "missing denial record"
    unless (q.aux 37).isNone && (r.tasks.read 2).isNone do bad "premature result"
  if (Tasks.Selection.select m r 1 {}).isSome then bad "continued after step limit"

private def write (q : Mutex.Start) (i : Nat) (v : Full.Value) : Mutex.Start :=
  let t := {(store q) with locals := (store q).locals.set i v}
  {q with data := HostBox.commit q.data ⟨t,q.data.next,q.data.stock⟩}

/-- A surplus wrapper can hide anywhere outside the two handle slots.
    No ordinary value can overlap either handle or the spawn temporaries. -/
private def parentEdits (q : Mutex.Start) : List Mutex.Start :=
  let spares := (List.range 48).filter fun i => i != 12 && i != 17
  let shadow := spares.map fun i => {q with aux := setSlot q.aux i (q.aux 12)}
  let occupied := [12,17,31,32,33,34,35,36,37,38,39].map fun i => write q i (number 7 .I64)
  let calls := q.data.host.calls
  let other := {calls with live := {calls.live with fid := 11}}
  shadow ++ occupied ++ [
    {q with aux := setSlot q.aux 12 none}, {q with aux := setSlot q.aux 17 none},
    {q with aux := setSlot q.aux 12 (some (.shared (.mutex 99)))},
    {q with aux := setSlot q.aux 17 (some (.shared (.atomic 99)))},
    {q with data := {q.data with next := 3}},
    {q with data := {q.data with host := {q.data.host with calls := other}}},
    write q 21 (number 1 .U64), write q 26 (number 0 .I64), write q 27 (number (-1) .I64)]

private def refuse (m : Mutex.Machine) (r : Mutex.Table) (i tag : Nat)
    (edits : List Mutex.Start) : IO Nat := do
  for (edit,k) in edits.zipIdx do
    let .fault .invalid := m.dispatch edit | bad s!"accepted invalid task {i} edit {k}"
    if (Tasks.Selection.select m (r.resume i tag edit) i {grant := true}).isSome then
      bad s!"continued invalid task {i} edit {k}"
  return edits.length

def main (files : List String) : IO Unit := do
  let [file] := files | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some (s,_,_,_,_) := Accept.inspect p | bad "unchecked scheduler"
  unless (EchoParent.Launch.inspect p).isSome do bad "missing launch contract"
  let m := Mutex.combined p grant (Accept.rest p (locateAt p grant))
  let mut before := s.firstPool
  for ticks in [29,30,33,34,35,38,57] do
    before ← step m before 1
    let q ← thread before 1 10
    unless q.ctrl.ticks == ticks && before.tasks.next == 2 do bad s!"parent tick {ticks}"
  registry before
  let q ← thread before 1 10
  unless launchCheck q do bad "first launch"
  if (Tasks.Selection.select m before 2 {}).isSome then bad "worker before fork"
  let invalidParent ← refuse m before 1 10 (parentEdits q ++ [
    write q 27 Full.empty, {q with aux := setSlot q.aux 35 (some (.task 2))},
    {q with ctrl := {q.ctrl with ticks := 60}}, {q with ctrl := {q.ctrl with ticks := 56}}])
  let some (z,req) := prepare p grant q | bad "no request"
  let occupied := {req with residual := setSlot req.residual req.dst (some (.task 2))}
  let extra := {req with entry := setSlot req.entry 4 (req.entry 3)}
  let socket := {req with entry := setSlot req.entry 0 (some (.num .i64 2))}
  let wake := {req with entry := setSlot req.entry 3 (some (.num .u64 1))}
  let malformed := [occupied,extra,socket,wake]
  for edit in malformed do
    if (materialize p z edit).isSome then bad "malformed worker request"
  let surplus := List.range' 4 44
  for i in surplus do
    let shadow := {req with entry := setSlot req.entry i (req.entry 1)}
    if (materialize p z shadow).isSome then bad s!"surplus entry alias at {i}"
  let denied ← step m before 1 false
  caller denied false
  paused m (← step m denied 1) false
  if (Tasks.Selection.select m denied 2 {}).isSome then bad "worker after denial"
  let accepted ← step m before 1 true
  caller accepted true
  if (Tasks.Selection.select m accepted 3 {}).isSome then bad "second worker"
  let c ← thread accepted 2 14
  handles c 1 2
  unless c.ctrl.live.fid == 14 && c.data.host.calls.live.fid == 14 && c.ctrl.ticks == 0 &&
      c.ctrl.saved.isEmpty && c.data.host.calls.saved.isEmpty && c.data.host.calls.room == 2 &&
      (store c).locals == (Child.scalars 1 0).locals do bad "bad child frame"
  let calls := {c.data.host.calls with room := 0}
  let oversized := {calls with room := 7}
  let some f := p.fns[14]? | bad "no closure"
  let some [⟨.Call none (.Fn 7) args [],0,a⟩,⟨.Return none,1,b⟩] := f.body | bad "wrong closure"
  let aliases := surplus.map fun i => {c with aux := setSlot c.aux i (c.aux 1)}
  for edit in aliases do
    if (workerTurn p edit).isSome then bad "worker dropped a surplus alias"
  let invalidChild ← refuse m accepted 2 14 ([
    {c with ctrl := Child.start (args ++ [Schema.Arg.Value (.Copy 3)]) a b},
    {c with data := {c.data with next := 3}},
    write c 0 (number 2 .I64), write c 3 (number 1 .U64),
    {c with aux := setSlot c.aux 0 (c.aux 1)}, {c with aux := setSlot c.aux 3 (c.aux 2)},
    write c 1 (number 0 .U64), write c 2 (number 0 .U64),
    {c with aux := setSlot c.aux 1 none}, {c with aux := setSlot c.aux 2 none},
    {c with aux := setSlot c.aux 2 (some (.shared (.atomic 1)))},
    {c with data := {c.data with host := {c.data.host with calls}}},
    {c with aux := setSlot c.aux 1 (some (.shared (.mutex 99)))},
    {c with aux := setSlot c.aux 2 (some (.shared (.atomic 99)))},
    {c with aux := setSlot (setSlot c.aux 1 (some (.shared (.mutex 2)))) 2 (some (.shared (.atomic 1)))},
    {c with data := {c.data with host := {c.data.host with calls := oversized}}}] ++ aliases)
  let served ← step m accepted 2
  caller served true
  let u ← thread served 2 14
  handles u 1 2
  let [up] := u.data.host.calls.saved | bad "caller slot"
  let [frame] := u.ctrl.saved | bad "caller cursor"
  let [.block win] := frame.stack | bad "saved stack"
  unless u.ctrl.live.fid == 7 && u.data.host.calls.live.fid == 7 && u.ctrl.ticks == 1 &&
      u.data.host.calls.room == 1 && up.fid == 14 && frame.fid == 14 && win.pc == 1 &&
      up.store.locals == (Child.scalars 1 0).locals && (store u).locals == (EchoStart.entry 1 0).locals &&
      u.data.stock == q.data.stock do bad "handoff"
  let post ← thread accepted 1 10
  let invalidReply ← refuse m accepted 1 10 (parentEdits post ++ [
    {post with aux := setSlot post.aux 35 none},
    {post with aux := setSlot post.aux 35 (some (.optional (some (.task 3))))},
    {post with aux := setSlot post.aux 35 (some (.optional (some (.num .u64 2))))},
    {post with aux := setSlot post.aux 37 (some (.task 2))},
    {post with ctrl := {post.ctrl with live := {post.ctrl.live with fid := 11}}}])
  let denial ← thread denied 1 10
  let invalidDenial ← refuse m denied 1 10 (parentEdits denial)
  let early ← step m accepted 1
  paused m early true
  let late ← step m served 1
  let swapped ← step m early 2
  for r in [late,swapped] do
    paused m r true
    let w ← thread r 2 14
    handles w 1 2
    unless w.ctrl.live.fid == 7 && w.ctrl.ticks == 1 &&
        w.data.host.calls.live.fid == 7 && (store w).locals == (store u).locals &&
        w.data.host.calls.room == 1 && r.tasks.next == 3 do bad "different order"
  IO.println "Echo dispatch: parent=10 ticks=28,38,57,62 denied=none granted=2 worker=14->7 tick=1 cells=1,2"
  IO.println "Echo parent paused at 64 in both orders on grant and alone on refusal."
  IO.println s!"Echo dispatch rejected {invalidParent} parent edits, {invalidChild} child edits, {invalidReply} grant edits, {invalidDenial} refusal edits, {malformed.length+surplus.length} malformed requests and 3 absent task selections."
