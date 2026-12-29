import HostCellFiniteResults

/-! Replay the grant on the same scheduler as setup. Compare polling
    before and after worker entry, increment and notification. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Mutex Accept
open Mutex.Accept.Finite
set_option autoImplicit false
set_option maxRecDepth 8192

private def failTest {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo finite detach " ++ why))

private def select (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : IO Mutex.Table := do
  let some t := Tasks.Selection.select m r i {grant := true} | failTest s!"task {i}"
  return t

private def live (r : Mutex.Table) (i tag : Nat) : IO Mutex.Start := do
  let some (.live actual q) := r.tasks.read i | failTest s!"slot {i}"
  unless actual == tag do failTest s!"tag {i}"
  return q

def main (args : List String) : IO Unit := do
  let [file] := args | failTest "expected reviewed Core"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some (p,f,s,z,_,g) := Detach.check bytes | failTest "proof premises"
  let m := Detach.machine p f (fun _ => .fault .trapped)
  let mut r := s.firstPool
  for _ in [:7] do r ← select m r 1
  let x ← live r 1 10
  let some (stop,t) := Detach.turn p x | failTest "consumption"
  let some (listener,node) := Detach.shutdown p f t | failTest "close"
  unless stop.ticks == 112 && t.ctrl.ticks == 114 && listener.ctrl.ticks == 121 &&
      Detach.status listener == -1 && node.ctrl.ticks == 125 && g.ctrl.ticks == 125 do
    failTest "timeline"
  let some mid := Post.firstFrame (Post.working x Detach.childId) | failTest "result"
  unless (Post.secondFrame {mid with grants := Post.source.grants}).isNone do
    failTest "missing grant"
  for j in [none,some 3] do
    unless (Detach.turn p (back z j)).isNone do failTest "wrong reply"
  let bad := {t with aux := setSlot t.aux 17 (some (.shared (.atomic 3)))}
  unless (Detach.shutdown p f bad).isNone do failTest "wrong counter"
  for i in [:Detach.test.length] do
    let sites := Detach.test.set i 999
    unless (runPathAt Finite.budget p f sites t).isNone do failTest "loop mutation"
  for x in [0,1] do
    let some (_,u) := Detach.cut p f g x | failTest "comparison"
    unless u.ctrl.ticks == 128 && place Raw.machine u.ctrl.live.stack == (if x == 0 then 72 else 71) do
      failTest "cutoff"
  IO.println "Echo finite detach: grant 2 consumed at 114, listener status -1 at 123, poll at 125."
  for early in [true,false] do
    let v ← if early then select m r 2 else pure r
    let u ← select m v 1
    let parent ← live u 1 10
    let worker ← live u 2 14
    unless worker.ctrl.live.fid == (if early then 7 else 14) && parent.ctrl.ticks == 126 &&
        (store parent).locals[46]? == some (EchoCounter.word 0) &&
        Tasks.Selection.readCell u 2 .atomic 3 == some (EchoCounter.word 0) &&
        Tasks.Selection.readCell u 1 .mutex 2 == some (EchoLock.stats 0 0) do failTest "loaded"
    let .fault .limit := m.dispatch parent | failTest "fault"
    unless (Tasks.Selection.select m u 1 {}).isNone do failTest "continued after limit"
    let after ← if early then pure u else select m u 2
    let w ← live after 2 14
    let .fault .trapped := m.dispatch w | failTest "service handoff"
  IO.println "Echo finite detach: both worker entry orders loaded 0, tick 128 blocked at 72. Load 1 blocks at 71."
  IO.println "Echo finite detach: rejected missing grant, 2 changed replies, wrong counter and 10 changed loop sites."
  let some _ := Finite.serviceCheck bytes | failTest "service"
  let fullRun := Finite.full p f
  let mut pool := s.firstPool
  for _ in [:7] do pool ← select fullRun pool 1
  for n in [:4] do
    let mut q := pool
    for _ in [:n] do q ← select fullRun q 2
    let word := if n < 2 then 0 else 1
    unless Tasks.Selection.readCell q 2 .atomic 3 == some (EchoCounter.word word) do
      failTest "increment timing"
    q ← select fullRun q 1
    let node ← live q 1 10
    let some (_,u) := Detach.branch p f node | failTest "live comparison"
    unless (store node).locals[46]? == some (EchoCounter.word word) &&
        (store u).locals[47]? == some (bit (decide (n ≥ 2))) &&
        place Raw.machine u.ctrl.live.stack == (if n < 2 then 72 else 71) &&
        u.ctrl.ticks == 128 do failTest "live cutoff"
    for _ in [n:3] do q ← select fullRun q 2
    let some (.done 14 _) := q.tasks.read 2 | failTest "worker completion"
    unless Tasks.Selection.readCell q 2 .atomic 3 == some (EchoCounter.word 1) &&
        Tasks.Selection.readCell q 1 .mutex 2 == some (EchoLock.stats 0 0) &&
        (Tasks.Selection.select fullRun q 2 {}).isNone do failTest "worker count"
    let final ← live q 1 10
    let .fault .limit := fullRun.dispatch final | failTest "parent continuation"
  IO.println "Echo finite scheduler: 4 poll positions read 0,0,1,1 and completed exactly one worker."
