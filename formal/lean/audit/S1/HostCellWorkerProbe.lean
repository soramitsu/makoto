import HostCellDecisionBytes

/-! Select the worker under both parent orders on the reviewed Core.
    Also feed admitted replies and counter values to the dispatched
    frame directly. These extra cases are local transition controls. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo worker " ++ msg))

private def advance (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m r i {grant := true} | failTest s!"stalled task {i}"
  return u

private def live (r : Mutex.Table) : IO Mutex.Start := do
  let some (.live 14 w) := r.tasks.read 2 | failTest "no worker"
  return w

private def tape (status : Int) : HostLive.Machine.Tape emptyObs := fun i a =>
  let reply : Host.Reply := if i == 0 then ⟨status,List.replicate 4096 90⟩ else ⟨-2,[]⟩
  if ok : Host.Admitted emptyObs a.call a.initial reply then ⟨reply,ok⟩
  else Host.fallback emptyObs a.call a.initial

private def reply (w : Mutex.Start) (status : Int) : Mutex.Start :=
  {w with data := {w.data with host := {w.data.host with tape := tape status}}}

private def trial (m : Mutex.Machine) (r : Mutex.Table) (x : Int) : IO Unit := do
  let w ← live r
  let before := w.data.host.world.history.length
  let status := (WorkerTurn.first w).status
  let next ← advance m r 2
  let q ← live next
  unless q.ctrl.live.fid == 7 && q.ctrl.saved.length == 1 &&
      q.data.host.calls.live.fid == 7 && q.data.host.calls.saved.length == 1 do failTest "changed caller"
  let some (.shared (.mutex 1)) := q.aux 1 | failTest "mutex"
  let some (.shared (.atomic 2)) := q.aux 2 | failTest "counter"
  let words := (store q).locals
  unless words[11]? == some (number status .I64) do failTest "read result"
  if 0 < status then
    unless q.ctrl.ticks == 22 && q.data.host.world.history.length == before+1 &&
        Tasks.Selection.readCell next 2 .atomic 3 == some (EchoCounter.word x) do failTest "positive"
  else
    unless q.ctrl.ticks == 20 && q.data.host.world.history.length == before+2 &&
        words[35]? == some (EchoCounter.word x) &&
        Tasks.Selection.readCell next 2 .atomic 3 == some (EchoCounter.word ((x+1) % (2:Int)^64)) do
      failTest "close and increment"
    let terminal ← advance m next 2
    let some (.done 14 result) := terminal.tasks.read 2 | failTest "worker failed to finish"
    unless result == Raw.Full.unit &&
        Tasks.Selection.readCell terminal 2 .atomic 3 == some (EchoCounter.word ((x+1) % (2:Int)^64)) &&
        (Tasks.Selection.select m terminal 2 {}).isNone do failTest "completed worker changed the counter"
    for bad in [{q with aux := fun i => if i == 7 then q.aux 1 else q.aux i},
        {q with aux := fun _ => none},{q with ctrl := {q.ctrl with saved := []}},
        {q with ctrl := {q.ctrl with ticks := 19}}] do
      if (Tasks.Selection.select m (next.resume 2 14 bad) 2 {}).isSome then
        failTest "malformed return"

def main (args : List String) : IO Unit := do
  let [path] := args | failTest "expected reviewed Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some (p,_) := Decision.inspect bs | failTest "unchecked first reply or setup"
  let some (s,_,_,z,_) := Accept.inspect p | failTest "setup"
  unless (EchoParent.Launch.inspect p).isSome && EchoHandoff.verify p && EchoClose.verify bs &&
      (Post.validate p z (Post.selected true)).isSome && (Post.validate p z (Post.selected false)).isSome do
    failTest "worker checks"
  let m := Decision.host p grant
  IO.println s!"Echo first tape reply: {(WorkerTurn.first z).status}"
  let mut r := s.firstPool
  for _ in [:8] do r ← advance m r 1
  let child ← advance m r 2
  let later ← advance m (← advance m r 1) 2
  for turn in [child,later] do
    trial m turn 0
    let w ← live turn
    for status in ([-4095,-1,0,1,4096] : List Int) do
      let q := reply w status
      unless (WorkerTurn.first q).status == status do failTest "inadmissible read"
      for x in ([0,2^64-1] : List Int) do
        let u := (turn.resume 2 14 q).replaceCell 2 (some ⟨.atomic,3,EchoCounter.word x⟩)
        trial m u x
    let closing := turn.resume 2 14 (reply w 0)
    for cell in [none,some ⟨.atomic,4,EchoCounter.word 0⟩,some ⟨.mutex,3,EchoCounter.word 0⟩] do
      if (Tasks.Selection.select m (closing.replaceCell 2 cell) 2 {}).isSome then failTest "bad cell"
    for bad in [{w with ctrl := {w.ctrl with ticks := 2}},{w with aux := fun _ => none},
        {w with ctrl := {w.ctrl with saved := []}}] do
      if (Tasks.Selection.select m (turn.resume 2 14 bad) 2 {}).isSome then failTest "bad frame"
  IO.println "Echo worker: 2 orders, 20 reply and counter cases, 14 completions, 6 bad cells and 62 bad frames rejected."
